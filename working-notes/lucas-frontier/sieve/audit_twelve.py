"""Dyadic field replay for twelve.md. Adapted from audit_orbit_index.py."""
from random import Random
from operator import xor
from functools import reduce
from math import cos, pi, prod
from functools import cache
from math import isqrt,gcd


class Space:
    """Row operations pivot on the *lowest* occupied bit."""
    def __init__(self, rows):
        self.pivots = {}
        for x in rows:
            self.add(x)

    def remainder(self, x):
        while x:
            bit = x & -x
            if bit not in self.pivots:
                break
            x ^= self.pivots[bit]
        return x

    def add(self, x):
        r = self.remainder(x)
        if r:
            self.pivots[r & -r] = r

    def __len__(self):
        return len(self.pivots)



@cache
def cyclo(n):
    f=(1<<n)+1
    for i in range(1,n):
        if n%i:continue
        g=cyclo(i)
        t=0
        while f:
            j=f.bit_length()-g.bit_length()
            assert j>=0
            f^=g<<j
            t^=1<<j
        f=t
    return f

def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return a

def sqr(a):
    return sum(1<<(2*i) for i in range(a.bit_length()) if a>>i&1)

def component(n,m):
    g=cyclo(n)
    for i in range(1,n):
        if g.bit_length()==m+1:break
        a=1<<i
        t=0
        for _ in range(m):
            t^=a
            a=rem(sqr(a),g)
        f=pgcd(t,g)
        if f!=1:g=f
    assert g.bit_length()==m+1
    return g

def audit(n,q,r,b,l0):
    G=r-1;roots=2*G+1;off=roots+G+1
    m=next(i for i in range(1,n) if pow(2,i,n) in (1,n-1))
    field=component(n,m if pow(2,m,n)==1 else 2*m)
    def mul(a,b):
        c=0
        while b:
            bit=b&-b
            c^=a<<(bit.bit_length()-1)
            b^=bit
        return rem(c,field)
    def sq(a):return mul(a,a)
    def inv(a):
        assert a
        u,v,x,y=a,field,1,0
        while u!=1:
            if u<v:u,v,x,y=v,u,y,x
            j=u.bit_length()-v.bit_length()
            u^=v<<j
            x^=y<<j
        assert mul(a,x)==1
        return x
    def times(*a):return reduce(mul,a,1)
    def sqrt(a):
        t=0
        word=enc(a)
        while word:
            i=word.bit_length()-1
            t^=root_basis[i]
            word^=1<<i
        assert sq(t)==a
        return t
    def artin(a):
        table={}
        for i in range(m):
            y=basis[i]
            x=y^sq(y)
            while x and x.bit_length() in table:
                c,d=table[x.bit_length()]
                x^=c
                y^=d
            if x:table[x.bit_length()]=x,y
        y=0
        while a:
            if a.bit_length() not in table:return None
            c,d=table[a.bit_length()]
            a^=c
            y^=d
        return y
    def fold(i):return min(i%n,-i%n)
    ids=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    d=len(ids)
    places=[]
    unused=set(ids)
    while unused:
        k=max(unused)
        places.append(k)
        for j in range(m):unused.remove(fold(k<<j))
    h=len(places)
    assert d==h*m
    powers=[1]
    for i in range(1,n):powers.append(rem(powers[-1]<<1,field))
    assert rem(powers[-1]<<1,field)==1 and len(set(powers))==n
    def eta(i):return powers[i%n]^powers[-i%n]
    rec=[0]+[inv(1^x) for x in powers[1:]]
    basis=[1]
    for i in range(1,m):basis.append(mul(eta(1),basis[-1]))
    root_basis=[1]
    for i in range(1,m):
        root_basis.append(mul(eta((n+1)//2),root_basis[-1]))
    assert all(sq(x)==y for x,y in zip(root_basis,basis))
    piv={}
    for i,e in enumerate(basis):
        y=1<<i
        while e.bit_length() in piv:
            a,b0=piv[e.bit_length()]
            e^=a;y^=b0
        assert e
        piv[e.bit_length()]=e,y
    def enc(x):
        y=0
        while x:
            a,b0=piv[x.bit_length()]
            x^=a;y^=b0
        return y
    def pack(cols):return sum(enc(x)<<(i*m) for i,x in enumerate(cols))
    def signs(fn):return sum(1<<j for j,a in enumerate(ids) if fn(a))
    factors=[j for j in range(3,n+1) if n%j==0 and all(j%k for k in range(2,isqrt(j)+1))]
    assert prod(factors)==n
    tau=min(i for i in range(2,n) if (i-1)%(n//q)==0 and pow(i,r,n)==1 and all(pow(i,j,n)!=1 for j in range(1,r)))
    t=next(j for j in factors if b%j!=1)
    assert (b-1)%(n//t)==0 and (q==t or any((tau-s*pow(t,j,n//t))%(n//t)==0 for j in range(d) for s in [-1,1]))
    print('N',n,'residue degree',m,'places',h,flush=True)
    def projected(u,rk):
        order=next(j for j in range(1,d+1) if pow(u,j,n)==1)
        assert order%2
        r=next(i for i in factors if u%i!=1)
        assert (u-1)%(n//r)==0
        chosen=Space([])
        def selected(a):
            g=gcd(a,n)
            f=n//g
            if f%r:return False
            a//=g
            orbit={s*a*pow(u,j,r)%r for s in (-1,1) for j in range(order)}
            start=min(orbit)
            if all(start*pow(u,j,r)%r!=a%r for j in range(order-1)):return False
            return all((a+1)%t for t in factors if t!=r and f%t==0)
        cols=[]
        V=Space([])
        # Include every a modulo sign, automatically covering smaller conductors.
        v=u+n if u%2==0 else u
        for a in range(1,n//2+1):
            # logarithmic digit of (z^(av/2)-z^(-av/2))/(z^(a/2)-z^(-a/2))
            x=pack(rec[a*k%n]^rec[a*k*v%n] for k in places)
            s=signs(lambda j:(a*j%(2*n)>n)!=(a*j*v%(2*n)>n))
            z=x|(s<<d)
            if selected(a) or selected(-a):
                assert chosen.remainder(z)
                chosen.add(z)
            if V.remainder(z):
                V.add(z)
                cols.append((x,s))
        digit_rank=len(Space(x for x,_ in cols))
        assert len(chosen)==len(V)==d-d//order
        print('  order',order,'digits',digit_rank,'joint',len(V),flush=True)
        return V,cols
    V,units=projected(tau,None)
    if not l0:projected(b,None)
    I=[fold(a*pow(tau,l,n)) for a in (1,b) for l in range(r)]
    assert len(set(I))==2*r
    for c in (0,1,-1,2):
        good=set(range(d+1))
        for u,span in [(tau,V)]:
            x=pack(sq(eta(k)^eta(k*u)) for k in places) if c==2 else 0
            piu=[ids.index(fold(k*u)) for k in ids]
            S=signs(lambda j:3*j>n if c==1 else 6*j<n if c==-1 else 4*j>n if c==3 else False)
            for j in tuple(good):
                A=S^((1<<j)-1)
                Z=A^sum(((A>>l)&1)<<i for i,l in enumerate(piu))
                if span.remainder(x^(Z<<d)):good.remove(j)
        print('  prefix',c,sorted(good),flush=True)
        assert good=={0:{0,d},1:{sum(j*3<n for j in ids)},-1:{sum(j*6<n for j in ids)},2:set(),3:{d//2}}[c]

    # Check precisely which primes can divide any branch difference.
    for i in I:
        for j in I:
            if i==j:continue
            for k in [i-j,i+j]:
                M=n//gcd(k,n)
                assert M>1 and (M not in factors or any((tau-s*pow(M,j,n//M))%(n//M)==0 for s in (1,-1) for j in range(d)))

    def curve(c):
        # Code 4 is the constant twist at infinity.
        image=Space([])
        orders=[]
        for j in ids:
            T=[fold(i*j) for i in I]
            H=[2*cos(2*pi*i/n) for i in T]
            u=[1 if c in (0,4) else t if c==3 else 1+c*t for t in H]
            F=T[-1]
            neg=sum(t<F for t in T[:-1])+sum(4*i>n if c==3 else 3*i>n if c==1 else 6*i<n if c==-1 else False for i in T)
            # Negative reciprocals first. Each side is in decreasing
            # denominator order. Check independently against direct cosines.
            order=sorted(range(roots),key=lambda a:((T[a]<F)^(neg%2),(-1)**neg*T[a]))
            B=prod(u)*prod(H[-1]-x for x in H[:-1])
            assert order==sorted(range(roots),key=lambda a:B/(H[a]-H[-1]))
            orders.append(order)
        for i in range(roots):
            mask=[sum(1<<a for a,P in enumerate(orders) if (P.index(i)+1)//2==j) for j in range(r)]
            for x,s in units:image.add((x<<(d*i))^sum((s&z)<<(d*(roots+j)) for j,z in enumerate(mask)))
        rank0=len(image)
        assert rank0==roots*len(units)
        def local(k0,k):
            A=[j*k for j in I]
            T=[eta(i) for i in A]
            def delta(i,j):return rec[(i-j)%n]^rec[(-i-j)%n]
            def unit(i):
                if c in (0,4):return 1,0
                if c==3:return eta(i),inv(sq(eta(i)))
                # L(1+eta) from the geometric sum, L(1-eta) by
                # (1+eta_i)(1-eta_i)=-(1+eta_{2i}).
                t=rec[i%n]^rec[3*i%n]
                return 1^eta(i),t if c==1 else t^1^sq(t)
            U,D=zip(*(unit(i) for i in A))
            f=A[-1]
            z=T[-1]
            B=times(*U,*(z^t for t in T[:-1]))
            dB=reduce(xor,D)^reduce(xor,(delta(f,i) for i in A[:-1]))
            R=[mul(B,inv(z^t)) for t in T[:-1]]
            L=[dB^delta(i,f) for i in A[:-1]]
            assert len(set(R))==roots
            def coords(v):return sum(enc(x)<<(k0*m+d*j) for j,x in enumerate(v))
            tors=[]
            for i in A[:-1]:
                v=[dB^delta(j,i)^delta(j,f)^delta(i,f) if j!=i else 0 for j in A[:-1]]
                v[A.index(i)]=reduce(xor,v)
                tors.append(coords(v))
            if c==4:
                x0=0
                direction=B
                center=coords([1^x for x in L])
            else:
                den=inv(z^int(c in (1,-1)))
                x0=mul(den,B)
                direction=mul(den,x0)
                center=coords([1^x^D[j]^D[-1] for j,x in enumerate(L)])
            def information(x):
                if x in R:return None
                g=[inv(x^a) for a in R]
                t=reduce(xor,g)
                y=sqrt(times(*(x^a for a in R)))
                return g,t,y
            def tangent(x,v):
                out=[]
                for _ in range(G):out.append(v);v=mul(x,v)
                return coords(out)<<(off*d)
            _,t,y=information(x0)
            D0=mul(direction,inv(y))
            deep=tangent(x0,D0)
            j=artin(mul(t,direction))
            if j==1:j=0
            shallow=None if j is None else tangent(x0,mul(D0,inv(1^j)))
            samples=[]
            span=Space([])
            rng=Random(k+n+c)
            for _ in range(G*3*m):
                x=reduce(xor,(e for e in basis if rng.getrandbits(1)),0)
                info=information(x)
                if info is None:continue
                g,t,y=info
                if not t:continue
                w=tangent(x,inv(mul(t,y)))
                if not span.remainder(w):continue
                span.add(w)
                # Lift first to a square. Solve directly for the correction
                # by forcing the *sum* of the coordinate digits to vanish.
                V=[mul(a,u) for a,u in zip(R,g)]
                J=[v^mul(sq(v),l) for v,l in zip(V,L)]
                corr=mul(reduce(xor,J),inv(sq(t)))
                col=[j^mul(corr,sq(u)) for j,u in zip(J,g)]
                assert not reduce(xor,col)
                samples.append(w^coords(col))
                if len(span)==G*(m-2):break
            assert len(span)==G*(m-2)
            return tors,samples,center,deep,shallow
        records=[local(k0,k) for k0,k in enumerate(places)]
        for ts,*_ in records:
            for a in ts:image.add(a)
        assert len(image)==rank0+2*G*h
        tangents=Space([])
        for _,samples,*_ in records:
            for a in samples:
                image.add(a)
                tangents.add(a>>(off*d))
        assert len(image)==rank0+G*d and len(tangents)==G*d-2*G*h
        def reject(y):
            assert image.remainder(y)
            return 'local' if tangents.remainder(y>>(off*d)) else 'matrix'
        deep=reject(reduce(xor,[a[3] for a in records]))
        assert not image.remainder(reduce(xor,[a[2] for a in records]))
        for a in records:image.add(a[2])
        assert len(image)==rank0+G*d+h-1
        shallow='inapplicable' if c==0 else 'AS' if any(a[4] is None for a in records) else reject(reduce(xor,[a[4] for a in records]))
        print('  twist',c,'global',rank0,'torsion',2*G*h,'tangent',len(tangents),'centers',h-1,'deep',deep,'shallow',shallow,flush=True)
    for c in [4,0,1,-1]:curve(c)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    from sys import argv
    for args in ([(145,29,7,86,5801),(183,61,5,4,367),(205,41,5,81,13121),
        (221,13,3,103,15913),(301,43,3,44,0),(305,61,3,16,0),
        (377,13,3,53,0),(407,37,3,38,0),(435,29,7,31,13921),
        (445,89,11,266,7121),(473,43,7,130,0),(489,163,3,40,0)]):
        if len(argv)==1 or str(args[0]) in argv[1:]:audit(*args)
