"""Independent diagnostics for critical-quarter.md. Python 3.10+, no packages."""
from math import gcd,isqrt
from functools import cache
from collections import Counter

@cache
def factors(n):
    out=[]
    t=2
    while t*t<=n:
        if n%t==0:
            out.append(t)
            while n%t==0:n//=t
        t+=1
    if n>1:out.append(n)
    return out

@cache
def kernel(n):
    return next(n//(k*k) for k in range(isqrt(n),0,-1) if n%(k*k)==0)

@cache
def criterion(m,D):
    s=[1,2]
    for p in factors(D):
        if m%p:s += [x*p for x in s]
    J=[i for i in range(m//4+1,m//2+1) if gcd(i,m)==1]
    for a in range(3,16,2):
        if gcd(a,m)>1:continue
        for x in range(1,min(m,10)):
            if sum(a*x*j*r//m-x*j*r//m for j in J for r in s)%2:return True
    return False

def arithmetic():
    count=Counter()
    for P in range(2,47,4):
        for Q in range(3,min(65,P*P//4),4):
            if gcd(P,Q)>1:continue
            D=kernel(Q)
            U=[0,1]
            for n in range(2,801):
                U.append(P*U[-1]-Q*U[-2])
                m=n//(n&-n)
                if n<13 or m<=3:continue
                if m%D==0:kind='no missing'
                elif criterion(m,D):kind='missing'
                else:continue
                w=abs(U[n])
                for t in [P*P-4*Q]+[U[n//p] for p in factors(n)]:
                    while (g:=gcd(w,t))>1:w//=g
                assert isqrt(w)**2!=w,(P,Q,n,w)
                count[kind,min(8,n&-n)]+=1
    print('Terms',sum(count.values()),sorted(count.items()))

# Arithmetic in F_256 = F_2[X]/(X^8+X^4+X^3+X^2+1).
@cache
def mul(x,y):
    ans=0
    while y:
        if y&1:ans^=x
        y>>=1
        x<<=1
        if x&256:x^=0x11d
    return ans

def inv(x):
    assert x
    z=1
    for _ in range(254):z=mul(z,x)
    return z

def multiply_binomial(A,z,j):
    B=A.copy()
    for i,a in enumerate(A):
        for k in range(len(A)-i):
            if k&j==k:B[i+k]^=mul(a,z)
    return B

def high_test():
    # Compute Y as a product modulo pi^d, prior to removing square units.
    # All monomial corrections are squares. Every lower odd coefficient
    # must vanish and the first odd one divided by the constant is 1/eta.
    checks=0
    for a in range(3,9):
        d=1<<(a-1)
        for z in range(2,256):
            A=[1]+[0]*(d-1)
            for j in range(1,d,2):A=multiply_binomial(A,z,j)
            assert not any(A[1:d-1:2])
            assert mul(A[-1],z^inv(z))==A[0]!=0,(a,z)
            checks+=1
    print('High-level products',checks)

def low_test():
    # The character bit at conductor 8m, including the prime-power case.
    checks=0
    for m in range(5,101,2):
        for D in range(3,m+1,4):
            if m%D or D!=kernel(D):continue
            A=[j for j in range(1,4*m,2) if gcd(j,m)==1 and
               ((j-1)//2+sum(pow(j,(p-1)//2,p)==p-1 for p in factors(D)))%2]
            for x in range(1,2*m,2):
                if x%m==0: continue
                for u0 in range(1,m):
                    if gcd(u0,m)>1:continue
                    e=sum(pow(u0,(p-1)//2,p)==p-1 for p in factors(D))%2
                    u=next(y for y in range(u0,u0+16*m,m) if y%16==(-1)**e%16)
                    assert sum(x*j*u//(8*m)-x*j//(8*m) for j in A)%2==0,(m,D,x,u)
                    checks+=1
    print('Character corrections',checks)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    high_test()
    low_test()
    arithmetic()
