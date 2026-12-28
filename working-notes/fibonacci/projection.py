"""Check the elementary parity projection and its sharpness over powers of three."""
from math import gcd, prod
from functools import cache

assert __debug__

@cache
def primes(n):
    out=[]
    k=2
    while k*k<=n:
        if n%k==0:
            out.append(k)
            while n%k==0:
                n//=k
        k+=1
    if n>1:
        out.append(n)
    return out

@cache
def active(m):
    return [j for j in range(m//6+1,m//2+1) if gcd(j,m)==1]

def J(m,u):
    return sum(j*u//m for j in active(m))%2

checks=levels=constant=0
for M in range(5,90,2):
    for s in range(1,120,2):
        if gcd(s,6*M)>1:
            continue
        divisors=[1]
        for p in primes(s):
            divisors += [d*p for d in divisors]
        base = J(M*s,s)
        values=set()
        for u in range(1,2*M,2):
            if u==M:
                continue
            value=J(M*s,s*u)^base
            assert value==sum(J(M,d*u)^J(M,d) for d in divisors)%2
            checks+=1
            if gcd(u,M)==1:
                values.add(value)
        if M in (9,27,81):
            assert (len(values)==1)==any(p%M in (1,M-1) for p in primes(s))
            levels+=1
            constant+=len(values)==1
print(checks,'projection differences checked, including nonunits')
print(levels,'powers-of-three tests,',constant,'constant projections, all predicted')
for M in (9,27,81,243,729,2187):
    L=M//3
    assert J(M,5)==1 and J(M,-1)==0
    hs={sum(J(M,h*u) for h in (1,1+2*L,1+4*L))%2
        for u in range(1,2*M,2) if u%3}
    assert len(hs)==1
    print('M =',M,'constant H sum =',hs.pop())
count=0
for p in range(5,20000,2):
    if primes(p)!=[p]:
        continue
    count+=1
    n=p-(2-p%4)
    T=n&-n
    assert J(p,-1)==0 and J(p,p+T)^J(p,p+T//2)==1
print(count,'odd primes larger than 3 checked for the two-point identity')
