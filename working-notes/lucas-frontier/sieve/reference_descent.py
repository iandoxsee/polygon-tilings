"""All coordinates, direct Jacobi symbols, all odd translates for small m."""
from math import gcd
from sympy import cyclotomic_poly,primefactors,legendre_symbol,jacobi_symbol


def failures(m):
    q=max(primefactors(m))
    h=m
    while h%q==0:
        h//=q
    X=[j for j in range(1,(m+1)//2) if gcd(j,m)==1]
    U=[r for r in range(1,2*m,2) if gcd(r,m)==1]
    rel=list(range(len(U)))
    if h>1 and q%h in (1,h-1):
        rel=[next(i for i,s in enumerate(U) if (s-r)%(2*h)==0) for r in U]
    else:
        rel=[0]*len(U)

    def project(v):
        return sum((int(a)^int(v[rel[i]]))<<i for i,a in enumerate(v))

    def prefixes(s):
        t=0
        yield t
        for j in X:
            t^=project([(s*j*r//m)%2 for r in U])
            yield t

    vectors=list(prefixes(1))
    if h>1 and 0 in vectors[1:-1]:
        yield 'H'
    if m%4==2:
        return
    ref=int(cyclotomic_poly(m,2))
    J=project([jacobi_symbol((pow(2,r,ref)-1)*pow(2,(1-r)//2,ref),ref)==-1 for r in U])
    L=project([legendre_symbol(r,q)==-1 for r in U]) if h==1 and q!=2 else 0
    goals={J^v^c for v in vectors for c in [0,L]}
    if any(v in goals for s in U for v in prefixes(s)):
        yield 'D'


if __name__=='__main__':
    for m in range(3,151):
        for kind in failures(m):
            print(m,kind)
