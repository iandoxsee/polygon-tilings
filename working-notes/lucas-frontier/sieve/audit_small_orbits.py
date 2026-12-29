"""Exact two-cutoff checks of the orbit obstruction. Python 3 standard library."""
from collections import Counter
from math import gcd, isqrt, prod


def primes(n):
    for q in range(3,n+1,2):
        if all(q%i for i in range(2,isqrt(q)+1)):
            yield q


def radical(n):
    return prod(i for i in [2,*primes(n)] if n%i==0)


def passes(n):
    x=1
    while True:
        if (x+1)%n==0:
            return True
        x=2*x%n
        if (x-1)%n==0:
            return False


def fold(a,m):
    x=a%m
    return min(x,m-x)


def orbit(q,e,d):
    m=q**e
    U=[x for x in range(1,m//2+1) if x%q and pow(x,2*d,m)==1]
    assert len(U)==d
    for u in U[1:]:
        # Check the lattice lower bound at a shortest vector.
        R=2*isqrt(m)+2
        x=min(range(1,R),key=lambda t:t*t+fold(u*t,m)**2)
        y=(u*x+m//2)%m-m//2
        assert x*x+y*y<R*R
        order=next(j for j in range(1,2*d+1) if pow(u,j,m)==1)
        assert (abs(x)+abs(y))**sum(gcd(i,order)==1 for i in range(order))>=m
    return U


def audit(q,e,b,c):
    m=q**e
    d=b*(2 if q%4==1 else 1)
    U=orbit(q,e,d)
    # For small m use all odd unit tests, otherwise only an initial segment.
    us=[i for i in range(1,min(2*m,129),2) if i%q]
    target=sum((pow(u,(q-1)//2,q)>1)<<i for i,u in enumerate(us))
    assert target
    sign=[sum(((u*x//m)%2)<<i for i,u in enumerate(us)) for x in range(m//2+1)]
    one=sum(1<<(x+len(us)) for x in range(1,m//2+1) if x%q)
    # A single marked position toggles every entry in its D-orbit.
    for x in range(1,m//2+1):
        if x%q:
            sign[x]|=sum(1<<(fold(u*x,m)+len(us)) for u in U)
    As=sorted({radical(H//2 if H%4==2 else H)
               for n in (q-1,q+1) for H in range(3,n+1)
               if n%H==0 and H&(H-1)})
    for A in As:
        data=Counter()
        sig=0
        for k in range(A*m):
            if k%q and gcd(k,A)==1:
                sig^=sign[fold(k,m)]
            data[sig]+=1
        matches=sum(v*data.get(s^target^bit,0) for s,v in data.items()
                    for bit in (0,one))
        if A**3<=q+1:
            c["small_A_grids"]+=1
            c["small_A_survivors"]+=matches
        c['grids']+=1
        c['pairs']+=(A*m)**2
        c['surviving_pairs']+=matches
        c['discarded_grids']+=b>1
        c['prime_only_grids']+=e==1 and not passes(q*((q-1)//((q-1)&-(q-1))))


if __name__=='__main__':
    for e,limit in [(1,239),(2,53),(3,17)]:
        c=Counter()
        for q in primes(limit):
            if q==3:continue
            F=(q-1)//((q-1)&-(q-1))
            b=next((b for b in [1,3,5,7,9] if F%b==0 and passes(q**(e-1)*(F//b))),0)
            if not b:continue
            audit(q,e,b,c)
        print("exponent",e,"prime bound",limit)
        for k in sorted(c):print(k,c[k])
