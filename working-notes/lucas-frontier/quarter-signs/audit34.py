"""Independent recurrence and Jacobi checks for the polynomial sign change."""
from math import gcd, isqrt, lcm, prod, pi, cos, ceil
from sympy import factorint, jacobi_symbol as J, totient
from functools import lru_cache

@lru_cache(None)
def primes(n):
    return tuple(factorint(n))

def layer(P,Q,n):
    u=[0,1]
    for _ in range(2,n+1):
        u.append(P*u[-1]-Q*u[-2])
    old=lcm(*(abs(u[n//p]) for p in primes(n)))
    x,y=divmod(abs(u[-1]),old)
    assert y==0
    return x

def adaptive(n):
    d=int(totient(n))//2
    i=next(j for j in range(2,n) if gcd(j,n)==1)
    # Floating point only proposes a parameter. The negative sign is
    # certified independently by recurrence and Möbius inversion.
    mid=sum(1/(4*cos(pi*r/n)**2) for r in (1,i))/2
    A=(8*n)**4
    k=round(mid*A/(8*n))*8*n-1
    u=[0,1]
    for _ in range(2,n+1):
        u.append(A*u[-1]-A*k*u[-2])
    num=den=1
    for mask in range(2**len(primes(n))):
        j=n//prod(p for i,p in enumerate(primes(n)) if mask>>i&1)
        if mask.bit_count()%2:den*=u[j]
        else:num*=u[j]
    Z,r=divmod(num,den)
    assert r==0 and Z<0 and gcd(Z,k)==1
    Q=8*abs(Z)
    B=Q*(A*Q-k-1)
    T=layer(1,Q,n)
    N=layer(1,-B,n)
    assert gcd(n,T)==1 and B>0 and B%(8*n)==0
    assert J(Q+B,N)==J(Q*(Q+B),T)==J(Z,A*Q-k)==-1
    assert isqrt(T)**2!=T
    return A,k,Z

def check():
    count=0
    for n in range(31,81):
        B=8*prod(p for p in primes(n) if p!=2)
        N=layer(1,-B,n)
        for P in range(1,6):
            for Q in list(range(-16,17))+[-B,-B+8]:
                if not Q or gcd(P,Q)>1 or P*P in (Q,4*Q):continue
                D=Q+B*P*P
                T=layer(P,Q,n)
                T//=gcd(T,n)
                assert J(D,N)==J(D*Q,T)
                count+=1
    print(count,'reduced step reciprocity checks passed')
    for n in range(31,61):adaptive(n)
    print('30 adaptive sign-change constructions passed')

if __name__=='__main__':check()
