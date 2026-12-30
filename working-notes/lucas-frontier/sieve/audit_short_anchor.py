"""Check all residual short progressions after the projected moment bound."""
from math import gcd
from sympy import primerange, isprime

def verify(p,q,d,j,i):
    m=p*q
    K=p*j+(i-p*j)%q
    if K//p!=j or K>m//2:return 0
    R=m//d
    if K==R:return 0
    D=max(d*K-m,m-d*(K+1))
    if D>2021 and j==q//d or D>20000:return 0
    if D*(D+5)<m:return 0
    r=D%d
    X=[x for x in range(r,D+1,d) if gcd(x,m)==1]
    S=set(X)
    assert S and D<=20000
    # Any single odd overlap contradicts failure.
    for u in range(1,m):
        if gcd(u,m)>1:continue
        if sum(min(u*x%m,-u*x%m) in S for x in X)%2:return 1
    raise AssertionError((p,q,d,j,i,K,X))

normal=extra=0
for q in primerange(79,5*(2021+5)+1):
    for p in primerange(7,min(q-2,2027)):
        if q%p in (1,p-1):continue
        for d in (3,6):
            s=q//d
            for i in (s,q-1-s):normal+=verify(p,q,d,s,i)
for q in primerange(79,11*(20000+5)+1):
    for v in (2,4):
        for e in (-1,1):
            if (v*q+e)%5:continue
            p=(v*q+e)//5
            if not isprime(p) or q%p in (1,p-1):continue
            s=q//6
            for j in (s-1,s+1):
                for i in (2*s-j,q-1-2*s+j):
                    extra+=verify(p,q,6,j,i)
print("Ordinary and singleton candidates excluded by direct odd overlaps:",normal,extra)
