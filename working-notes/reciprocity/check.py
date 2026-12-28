"""Small direct checks on the floor-sum identities, using no lookup tables."""
from math import gcd
from functools import lru_cache
assert __debug__

@lru_cache(None)
def J(m,h):
    return sum((i*h)//m for i in range(m//6+1,m//2+1) if gcd(i,m)==1)%2

def R(m,u):
    return sum((i*u)//m for i in range(m//6+1,m//2+1))%2

def slices(m,u):
    return sum(m//2-max(m//6,(j*m-1)//u) for j in range(1,(u+1)//2))%2

def factors(n):
    out=[]
    p=3
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p+=2
    if n>1:out.append(n)
    return out

def f(k,v):
    return sum((v*i)//k+(2*v*i)//k for i in range(k//6+1,k//3+1))%2

def H(m,x):
    n=m
    while n%3==0:n//=3
    t=m//n
    assert t!=3
    out=0
    for e in range(1,n+1):
        if n%e: continue
        h=gcd(x,e)
        k=m//n*(e//h)
        out^=f(k,x//h)
        if t!=1:out^=f(k//3,x//h)
    return out

assert J(25,3)==1 and J(25,7)==0
for m in range(5,5001,2):
    primes=factors(m)
    divs=[m]
    for p in primes:divs+=[d//p for d in divs]
    zero=legendre=True
    for u in range(3,min(161,2*m),2):
        if gcd(m,u)>1:continue
        j=J(m,u)
        assert j==sum(slices(d,u) for d in divs)%2
        zero &= j==0
        q=primes[-1]
        legendre &= len(primes)==1 and j==(pow(u,q//2,q)!=1)
        if not zero and not legendre:break
    assert not zero and legendre==(m==5)
for m in range(5,401,2):
    for u in range(1,50,2):
        assert slices(m,u)==R(m,u)==slices(m+12*u,u)
        if gcd(m,u)!=1:continue
        for x in range(1,32,2):
            if x%m==0:continue
            if gcd(x,m)%3:
                h=gcd(x,m)
                assert (R(m,x*u)^R(m,x))==(R(m//h,x//h*u)^R(m//h,x//h))
            if m%3==0 and m%9!=0:
                n=m//3
                if x%n:
                    assert (J(m,3*x*u)^J(m,3*x))==(J(n,3*x*u)^J(n,3*x))
            elif (m%3!=0 or x%3) and all(m%(p*p)!=0 for p in factors(m) if p>3):
                assert (J(m,x*u)^J(m,x))==(H(m,x*u)^H(m,x))
print("Direct sign checks through 5000 and small reduction identities passed.")
