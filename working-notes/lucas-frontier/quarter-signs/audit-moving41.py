"""Independent check in the CRT trace basis using paired sign bits."""
from pathlib import Path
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
            tests.append((v,sig))
    dmask=sum(1<<j for j in U)
    # Real trace of each basis element is 1 modulo 2.
    trace={i:sum((int(gcd(i+j,p)==1)^int(gcd(i-j,p)==1))<<j for j in U) for i in U}
    assert all((mul(eta(1),eta(j))&dmask).bit_count()%2==trace[1]>>j&1 for j in U)
    @cache
    def digits(x):
        # The trace pairing of eta_i and eta_j is read from i+j and i-j.
        # Tr(eta_b) mod 2 is phi(p)/phi(p/gcd(b,p)) mod 2.
        yr=sum(((x&trace[i]).bit_count()%2)<<i for i in U)
        return sum(((yr&t).bit_count()%2)<<j for j,(t,_) in enumerate(tests))
    def image(a):
        return sum(((a&t).bit_count()%2)<<i for i,(_,t) in enumerate(tests))
    width=len(tests)
    J={i for i in U if fold(pow(i,d//(d&-d),p))==1}
    assert set(H)<=J and (k in J or (p==1785 and k==2))
    for l in factorint(p):
        m=p//l
        assert m>l+1
        left={min(j%m,-j%m) for j in H}
        right={min(j*k%m,-j*k%m) for j in H}
        decomposition={min(pow(l,j,m),-pow(l,j,m)%m) for j in range(d)}
        assert left.isdisjoint(right) or left<=decomposition
    def orbits(indices,mult,mod):
        return {tuple(sorted({min(i*a%mod,-i*a%mod) for a in mult})) for i in indices}
    vals={0}
    y=digits(eta(2)^add(eta(2*a) for a in J))
    orbmasks=[sum(1<<j for j in row) for row in orbits(U,J,p)]
    def projection(v):
        return v^sum(m for m in orbmasks if (m&v).bit_count()%2)
    basis={}
    for x,t in tests:
        v=projection(x&dmask)^(projection(t)<<p)
        while v:
            y=v&-v
            if y in basis:v^=basis[y]
            else:basis[y]=v;break
    assert len(basis)==d-d//len(J)
    print(p,'combined rank',len(basis),flush=True)
    cuts=[projection(sum(1<<i for i in U if i<=x)) for x in [0]+U]
    for t in cuts:
        assert y^image(t) not in vals
        for a in [0,projection(sum(1<<i for i in U if 3*i>p)),projection(sum(1<<i for i in U if 6*i<p))]:
            assert t==a or image(t^a) not in vals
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
            return 0 if i==j else s((i+j)%p)^s((i-j)%p)^denom(i)^denom(j)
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
        # Choose the bits of adjacent pairs first. Correct the common
        # orbit sum by toggling every label in this embedding.
        for i in C:
            v=sum(1<<fold(i*j) for j in H)
            for a,b in order(i):
                u=[0,0]
                for j in (a,b):u[j//h]^=1<<fold(i*H[j%h])
                for j in (0,1):
                    if u[j].bit_count()%2:u[j]^=v
                elim(image(u[0])^(image(u[1])<<width),True)
        assert len(piv2)==d-d//h
        t0=len(piv2)
        def mismatch(x,y):
            arr=[shift(v,j) for v in [x,y] for j in H]
            out=[]
            for i in (0,h):
                z=arr[i]^add(mul(pair(T[i],j),shift(arr[i]^u,2)) for j,u in zip(T,arr))
                out.append(digits(proj(z)))
            return out[0]^(out[1]<<width)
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
        print(p,c,'pair and valuation rank',t0,'joint rank',len(piv2),
              'deep',deep if isinstance(deep,str) else 'nonzero',
              'shallow',shallow if isinstance(shallow,str) else 'nonzero',flush=True)
    for c in (None,2,-2,1,-1):run(c)

if __name__=='__main__':
    assert __debug__
    import sys
    check(*map(int,sys.argv[1:]))
