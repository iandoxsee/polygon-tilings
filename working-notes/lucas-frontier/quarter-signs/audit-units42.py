"""Direct membership in projected unit images for moving41.md.

CRT, residue algebra, Artin-Schreier and local tests adapted from
audit-moving41.py. No trace pairings or reciprocity equations are used.
Run python3 audit-units42.py with no arguments for the six rows.
"""
from functools import reduce,cache
from operator import xor
from math import gcd
from sympy import factorint

def add(xs):return reduce(xor,xs,0)
def check(p,h,k,g):
    fold=lambda i:min(i%p,-i%p)
    U=[i for i in range(1,p//2+1) if gcd(i,p)==1]
    d=len(U)
    H=[fold(pow(g,i,p)) for i in range(h)]
    assert len(set(H))==h and fold(g**h)==1 and k not in H
    def parts(G):
        return sorted({tuple(sorted(fold(i*j) for j in G)) for i in U})
    D=list(dict.fromkeys(fold(pow(2,i,p)) for i in range(d)))
    C=[a[0] for a in parts(H)]
    cycles=[[fold(i*j) for j in D] for i,*_ in parts(D)]
    places=parts({fold(i*j) for i in H for j in D})
    @cache
    def red(i):
        # Replace the zero exponent in any prime tensor factor.
        for q in factorint(p):
            if i%q==0:return add(red((i+a*p//q)%p) for a in range(1,q))
        return 1<<i
    tab=[red(i) for i in range(p)]
    def bits(x):
        while x:
            y=x&-x
            yield y.bit_length()-1
            x^=y
    def normalize(x):return add(tab[i] for i in bits(x))
    mask=(1<<p)-1
    one=red(0)
    eta=lambda i:red(i%p)^red(-i%p)
    def mul(x,y):
        return normalize(add((y<<j&mask)^(y>>(p-j)) for j in bits(x)))
    def shift(x,a):return sum(1<<(i*a%p) for i in bits(x))
    def proj(x):
        for part in orbitbits:
            if (x&part).bit_count()%4:x^=part
        return x
    orbitbits=[sum(eta(i) for i in r) for r in parts(H)]
    def art(x):
        z=0
        for r in cycles:
            b=0
            for j in r:
                b^=x>>j&1
                if b:z^=eta(j)
            if b:return None
        assert z^shift(z,2)==x
        return z
    @cache
    def s(i):return add(tab[j*i%p] for j in range(1,p,2))
    tests=[]
    for f in range(3,p+1,2):
        if p%f:continue
        b=p//f
        for a in range(1,f,2):
            if gcd(a,f)!=1:continue
            v=s(a*b%p)^s(b)
            sig=sum((int((a*j)%(2*f)>f)^int(j%(2*f)>f))<<j for j in U)
            # u = sum_{r=0}^{a-1} Z^{b*(r-(a-1)/2)}.
            # In delta u = (sigma2 u - u^2)/2 mod 2, count unordered
            # pairs r<t by their sum, without using logarithmic rules.
            delta=add(tab[b*(i-a+1)%p] for i in range(1,2*a-2)
                      if ((i+1)//2 - max(0,i-a+1))%2)
            u=add(tab[b*(i-a//2)%p] for i in range(a))
            assert mul(v,shift(u,2))==delta
            assert shift(v,p-1)==v
            tests.append((v,sig))
    dmask=sum(1<<j for j in U)
    J={i for i in U if fold(pow(i,d//(d&-d),p))==1}
    assert set(H)<=J and (k in J or (p==1785 and k==2))
    for l in factorint(p):
        m=p//l
        assert m>l+1
        left={min(j%m,-j%m) for j in H}
        right={min(j*k%m,-j*k%m) for j in H}
        decomposition={min(pow(l,j,m),-pow(l,j,m)%m) for j in range(d)}
        assert left.isdisjoint(right) or left<=decomposition
    def reduce_by(x,rows):
        for bit,row in rows.items():
            if x&bit:x^=row
        return x
    def image_basis(group):
        masks=[sum(1<<j for j in row) for row in parts(group)]
        def e(x):
            return x^sum(m for m in masks if (x&m).bit_count()%2)
        basis={}
        for v,t in tests:
            x=e(v&dmask)|(e(t)<<p)
            while x:
                bit=x&-x
                if bit in basis:x^=basis[bit]
                else:basis[bit]=x;break
        assert len(basis)==d-d//len(group)
        return e,dict(sorted(basis.items()))
    eJ,full=image_basis(J)
    cuts=[eJ(sum(1<<i for i in U if i<=x)) for x in [0]+U]
    for t in cuts:
        assert reduce_by(eJ(eta(2)&dmask)|(t<<p),full)
        for a in [0,eJ(sum(1<<i for i in U if 3*i>p)),eJ(sum(1<<i for i in U if 6*i<p))]:
            assert t==a or reduce_by((t^a)<<p,full)
    eH,small=image_basis(H)
    lifts={b:v for b,v in small.items() if b<=mask}
    kernel=[v>>p for b,v in small.items() if b>mask]
    print(p,'J rank',len(full),'H rank',len(small),'H digit rank',len(lifts),
          'H digit kernel',len(kernel),'K and fixed dyadic places',len(cycles),len(places),flush=True)
    T=H+[fold(k*i) for i in H]
    def run(c):
        def root(i):
            if c is None:return eta(i)
            z=s(i)^s((3 if c%2 else 2)*i%p)
            assert mul(z,eta(i)^(one if c%2 else 0))==one
            return z
        A=[root(i) for i in T]
        S=add(A)
        def denom(i):
            if c in (None,2,-2):return 0
            z=root(i)
            return z if c==-1 else z^shift(z,2)
        def pair(i,j):
            if i==j:return 0
            # Inverse charts reverse the numerator of a_i-a_j.
            return s((i+j)%p)^s((i-j)%p)^denom(i)^denom(j)^(one if c is not None else 0)
        def delta(i):
            if c is None:return one
            bit=(1+c*(c+1)//2)%2
            return mul((one if bit else 0)^(eta(i) if c%2 else 0),shift(root(i),4))
        for i,a in zip(T,A):
            for j,b in zip(T,A):
                if i==j:continue
                assert mul(pair(i,j),shift(a^b,2))==delta(i)^delta(j)^mul(b,a^b)
        def order(i):
            def key(j):
                t=fold(i*T[j])
                if c is None:return -t
                return (int(c==-2 or c==-1 and 3*t<p or c==1 and 6*t<p),t)
            o=sorted(range(2*h),key=key)
            return list(zip(o[::2],o[1::2]))
        piv2={}
        def elim(x,insert=False):
            while x:
                b=x&-x
                if b not in piv2:
                    if insert:piv2[b]=x
                    break
                x^=piv2[b]
            return x
        # Each constraint reads exactly two bits (on either side).
        checks=[]
        for i in C:
            for a,b in order(i):
                checks.append(sum(1<<(p*(j//h)+fold(i*H[j%h])) for j in (a,b)))
        def unequal(x,y):
            both=x|(y<<p)
            return sum(((m&both).bit_count()%2)<<i for i,m in enumerate(checks))
        for sign in kernel:
            elim(unequal(sign,0)<<(2*p),True)
            elim(unequal(0,sign)<<(2*p),True)
        assert len(piv2)==2*len(kernel)
        t0=len(piv2)
        def mismatch(x,y):
            arr=[shift(v,j) for v in [x,y] for j in H]
            out=[]
            for i in (0,h):
                z=arr[i]^add(mul(pair(T[i],j),shift(arr[i]^u,2)) for j,u in zip(T,arr))
                digit=eH(z&dmask)
                assert digit==proj(z)&dmask
                out.append(reduce_by(digit,lifts))
            a,b=out
            return (a&mask)|((b&mask)<<p)|(unequal(a>>p,b>>p)<<(2*p))
        for cycle in cycles:
            x=proj(sum(eta(i) for i in cycle))
            if x:elim(mismatch(x,0),True);elim(mismatch(0,x),True)
        r=len(piv2)-t0
        assert r==2*(len(cycles)-len(places))
        def elementary(i):
            v=[one]+[0]*4
            for j,t in enumerate(A):
                if j==i:continue
                for l in range(4,0,-1):v[l]^=mul(v[l-1],t)
            return v
        E=[elementary(i) for i in (0,h)]
        def test(y,second=False):
            x=[]
            for v in E:
                z=art(proj(mul(y,v[2])^(v[4] if second else 0)))
                if z is None:return 'trace'
                x.append(proj(z))
            a=mismatch(*x)
            return a.bit_count() if elim(a) else 0
        deep=test(one)
        assert deep
        for a in places:elim(mismatch(0,sum(eta(i) for i in a)),True)
        assert len(piv2)-t0==2*len(cycles)-len(places)-1 and not elim(mismatch(0,one))
        shallow='-'
        if c not in (2,-2):
            b=art(S)
            if b is None:shallow='AS'
            else:
                # Odd averaging takes an arbitrary solution to an H-fixed one.
                b^=proj(b)
                v=one
                for _ in D[1:]:v=shift(mul(v,S),2)
                u=mul(b,v)^one^mul(S,v)
                assert mul(S,shift(u,2))^u==one
                shallow=test(shift(u,2))
                assert shallow
        print(p,c,'kernel pair rank',t0,'torsion',r,'with branches',len(piv2)-t0,
              'deep',deep if isinstance(deep,str) else 'nonzero',
              'shallow',shallow if isinstance(shallow,str) else 'nonzero',flush=True)
    for c in (None,2,-2,1,-1):run(c)

def central():
    """Negative control at 1785, followed by the projective residue screen."""
    n,l=1785,42841
    assert l%(8*n)==1 and factorint(l)=={l:1}
    # t^2 - (19-t) = 20*t - 104. Conjugation at 2 is nontrivial.
    assert 21%8==5 and (19+1)%4==0 and (85+19)%4==0
    assert 19**2-21==4*85 and 0<19
    squares={a*a%l for a in range(1,l)}
    assert len(squares)==l//2
    roots=[a for a in range(l) if a*a%l==21]
    assert len(roots)==2
    tvals=[(19+a)*pow(2,-1,l)%l for a in roots]
    assert all(v!=0 and v not in squares for v in tvals)
    print(n,'t nonsquare values at',l,tvals)
    z=next(z for z in range(2,l) if pow(z,n,l)==1 and all(
           pow(z,n//r,l)!=1 for r in [3,5,7,17]))
    def eta(i):return (pow(z,i,l)+pow(z,-i,l))%l
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    H=[1,256,pow(256,2,n)]
    triples={tuple(sorted(eta(i*j) for j in H)) for i in U}
    assert len(triples)==128 and len({a for row in triples for a in row})==384
    def character(x):
        return 0 if x%l==0 else 1 if x%l in squares else -1
    # Test the literal lambda=1+b*eta, including b=0, at every
    # projective residue. Only nonzero terms constrain agreement.
    for b in (0,1,-1):
        data=[[(a,character(1+b*a)) for a in row] for row in triples]
        assert all(y for row in data for a,y in row)
        def chars(x,row):
            return {(1 if x is None else character(x-a))*y for a,y in row}
        def possible(x):
            return all(len(chars(x,row)-{0})<=1 for row in data)
        survivors=[x for x in [None,*range(l)] if possible(x)]
        assert survivors==([None,2,l-2] if b==0 else [-b%l])
        for x in survivors:
            assert set.union(*(chars(x,row) for row in data)) in ({1},{-1})
        print(n,'lambda coefficient',b,'survivors',survivors)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Leave assertions enabled')
    import sys
    rows=[(1155,3,16,164),(1365,3,16,211),(1785,3,2,256),
          (1995,3,16,106),(2145,5,16,194),(2415,3,16,689)]
    requested=set(map(int,sys.argv[1:]))
    assert requested<={row[0] for row in rows}
    if not requested or 1785 in requested:central()
    for row in rows:
        if not requested or row[0] in requested:check(*row)
