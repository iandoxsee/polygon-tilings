"""Finite checks for odd-phase.md. Only local and sign identities are tested."""
from math import isqrt,gcd


def multiply(x, y, P, Q):
    # Basis 1,a with a^2=P*a-Q, reduced modulo 4.
    c, d = x
    e, f = y
    return ((c*e-Q*d*f) % 4, (c*f+d*e+P*d*f) % 4)


def dyadic(P,Q,p,r):
    a,b=(0,1),(P%4,3)
    if r==2: a,b=multiply(a,a,P,Q),multiply(b,b,P,Q)
    def power(x):
        y=(1,0)
        for _ in range(p):
            y=multiply(x,y,P,Q)
        return y
    u,v=(a,b) if p%6==1 else (b,a)
    # For a reversed index the W ratio gets an extra overall minus.
    assert any(power(a)==multiply((c,0),u,P,Q) and
               power(b)==multiply((c,0),v,P,Q) for c in (1,3))


def row(q,k,i):
    # Centered Phi_k(zeta^(2i)) has sign given directly by the
    # inverse-paired roots. The representative is i^{-1}, since the
    # row used in the proof indexes signs by inverse embeddings.
    x=2*pow(i,-1,q)%q
    return sum(j*q < min(x,q-x)*k for j in range(1,k//2+1)
               if gcd(j,k)==1)%2


def R(q,i):
    x=pow(i,-1,q)
    return int(3*min(x,q-x)>q)


def check(q,k):
    divisors = [e for e in range(1,k+1) if k%e==0]
    for i in range(1,q//2+1):
        lhs=row(q,k,i)^row(q,k,i*pow(3,-1,q))
        rhs=sum(R(q,i*pow(2*e,-1,q)) for e in divisors)%2
        assert lhs==rhs


if __name__=='__main__':
    primes=[n for n in range(5,251) if all(n%i for i in range(2,isqrt(n)+1))]
    for P in (1,3):
        for Q in (1,3):
            for p in primes:
                for r in [1,2]:dyadic(P,Q,p,r)
    print('Dyadic comparisons:',8*len(primes))
    cases=[(q,k) for q in primes if q%4==3 for k in
           (5,7,11,13,15,21,35,55,65,77,91,105,143,385) if gcd(q,k)==1]
    for q,k in cases:
        check(q,k)
    print('Reversed-sign coordinates:',sum(q//2 for q,k in cases))
