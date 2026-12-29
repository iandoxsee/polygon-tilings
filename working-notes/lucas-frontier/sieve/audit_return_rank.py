"""Exact quotient and return checks. Python 3.10+, SymPy."""
from math import gcd, isqrt, prod
from sympy import primerange, divisors, mobius, jacobi_symbol
from functools import lru_cache

@lru_cache(None)
def inds(n):
    return [[int(d) for d in divisors(n) if mobius(n//d)==s] for s in (1,-1)]

def rank(P,Q,q):
    x,y=0,1
    for i in range(1,q+2):
        if y==0:
            return i
        x,y=y,(P*y-Q*x)%q
    raise AssertionError((P,Q,q))

def check(P,Q,q,H,e):
    n=H*q**e
    a,b=inds(n)
    U=[0,1]
    for _ in range(2,n+1):
        U.append(P*U[-1]-Q*U[-2])
    top,bot=(prod(U[d] for d in ds) for ds in (a,b))
    assert top%bot==0
    A=abs(top//bot)
    assert A%q==0 and A%(q*q)!=0,(P,Q,q,H,e)
    m=n//q
    r=next(i for i in range(3,2*q,2) if pow(i,q//2,q)==q-1)
    # Evaluate the sampled quotient directly. Its denominator vanishes mod q.
    B=2*U[m+1]-P*U[m]
    C=Q**m
    x,y=0,1
    for _ in range(1,r):
        x,y=y,B*y-C*x
    assert (y-r*pow(U[m+1],r-1,q))%q==0
    assert jacobi_symbol(y,q)==-1
    if P*P>4*Q and (P%2==0 or Q%4==0):
        assert A%2 and jacobi_symbol(y,A)==1
    return isqrt(A//q)**2==A//q

if __name__=='__main__':
    assert __debug__
    fail=[]
    stats=[0,0,0]
    for P in range(1,31):
        for Q in range(-20,81):
            if gcd(P,Q)!=1 or Q==0 or (Q==1 and P<=2):
                continue
            for q in primerange(3,24):
                if P*Q*(P*P-4*Q)%q==0:
                    continue
                H=rank(P,Q,q)
                for e in [1,2,3]:
                    n=H*q**e
                    if n>1024:
                        continue
                    if check(P,Q,q,H,e):
                        assert P*P<4*Q or n==12
                        fail.append((P,Q,n))
                    stats[0]+=1
                    stats[1]+=P*P>4*Q
                    stats[2]+=P*P>4*Q and (P%2==0 or Q%4==0)
    print('Returns, real, elementary symbol comparisons:',*stats)
    print('Absolute cyclotomic factor equal to q times a square:',fail)
