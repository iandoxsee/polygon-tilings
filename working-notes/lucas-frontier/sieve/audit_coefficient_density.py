"""Check the finite combinatorial steps. No density conclusion follows here."""
from math import isqrt, gcd, prod, log
from itertools import combinations
def split(n):
    p=2
    while p*p<=n:
        if n%p==0:
            v=0
            while n%p==0:
                n//=p; v+=1
            yield p,v
        p+=1
    if n>1:yield n,1

def divisors(n):
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            yield i
            if i*i<n:yield n//i

covered=full=0
for n in range(2,20001):
    fac=dict(split(n))
    blocks=[p**v for p,v in fac.items()]
    assert {v for v in divisors(n) if gcd(v,n//v)==1}=={
        prod(ss) for j in range(len(blocks)+1) for ss in combinations(blocks,j)}
    if min(fac.values())>=2:
        full+=1
        b=prod(p for p,v in fac.items() if v%2)
        a=isqrt(n//b**3)
        assert n==a*a*b**3 and n>=prod(fac)**2
    # Finite toy cutoffs for the two-prime deletion and reconstruction.
    Y,Z=3,7
    if any(p>Y and v>1 for p,v in fac.items()):continue
    small=prod(p**v for p,v in fac.items() if p<=Y)
    for u in divisors(n):
        v=n//u
        if not n/4<=u*u<=4*n:continue
        p,q=max(dict(split(u)),default=1),max(dict(split(v)),default=1)
        if min(p,q)<=Z:continue
        w=n//(p*q)
        r=prod(l for l in dict(split(w)) if l>Y and u%l==0)
        assert u%(p*r)==0 and small%(u//(p*r))==0
        assert abs(log(p)+log(r)-log(n)/2)<=log(2*small)+1e-10
        covered+=1
print(19999,'unitary divisor sets,',full,'squareful decompositions,',covered,'two-prime splits')
