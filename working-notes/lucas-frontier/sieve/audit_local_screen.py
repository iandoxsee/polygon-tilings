"""Exact modular tests using only U and Möbius inversion. Python 3.10+, SymPy.
Run with assertions enabled. Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd, lcm
from functools import lru_cache
from sympy import factorint, isprime, primerange, legendre_symbol


@lru_cache(None)
def mobius_terms(n):
    terms = [(n,1)]
    for p in factorint(n):
        terms += [(j//p,-sign) for j,sign in terms]
    return terms


def U(P,Q,n,m):
    a,b = 0,1
    for bit in bin(n)[2:]:
        a,b = a*(2*b-P*a)%m,(b*b-Q*a*a)%m
        if bit == '1':
            a,b = b,(P*b-Q*a)%m
    return a


def residue(P,Q,n,p,k):
    mod = p**k
    acc = 1
    val = 0
    for j,sign in mobius_terms(n):
        extra = 4
        while True:
            u = U(P,Q,j,mod*p**extra)
            v = 0
            while v<=extra and u%p==0:
                u//=p
                v+=1
            if v<=extra:
                break
            extra*=2
            assert extra<1024
        acc = acc*pow(u,sign,mod)%mod
        val += sign*v
    assert val>=0
    return acc*p**val%mod


def branch():
    count = [0,0,0,0]
    for p in primerange(3,44):
        for P in range(1,p+1):
            for Q in range(2,p+2):
                if gcd(P,Q)>1:
                    continue
                chi = int(legendre_symbol(P*P-4*Q,p))
                t = p-chi if chi else p-1
                for sgn in (-1,1):
                    r = next(r for r in range(p+2,10000) if (r-sgn)%t==0 and isprime(r))
                    q = next(q for q in range(p+2,1000) if q!=r and isprime(q))
                    n = (r*q)**(1+P%2)*p**(Q%3)
                    a = residue(P,Q,n,p,1)
                    assert pow(a,(p-1)//2,p)==1,(P,Q,n,p)
                    count[chi+1 if Q%p else 3] += 1
    print('inert, repeated, split, prime dividing Q:',count)


def progression():
    count = 0
    for B in (3,5,7,11,17,23):
        H = 2*lcm(*range(1,B+2))
        r = next(1+j*H for j in range(1,1000) if isprime(1+j*H))
        for t in (1,2,6,15,r,21*r,10*r*r):
            for P,Q in [(1,4),(1,-4),(33,32),(3,2),(4,3),(2,-3),(3,5),(9,25)]:
                for p in primerange(2,B+1):
                    k = 1
                    if Q%p:
                        while p**(k+1)<=B:
                            k+=1
                    assert residue(P,Q,r*t,p,k)==1,(P,Q,t,r,p,k)
                    if Q%8==0 and p==2:
                        assert residue(P,Q,r*t,p,3)==1
                    count+=1
        print('bound, index prime:',B,r)
    print('progression congruences:',count)


def earlier():
    n = 55441*13*17
    assert all(55440%j==0 for j in range(1,12))
    count, largest = 0, 1
    for P,Q in [(1,4),(1,-4),(33,32),(3,2),(4,3),(2,-3),(3,5),(9,25),(129,128),(17,64)]:
        primes = set(factorint(abs(P*Q*(P*P-4*Q))))
        a,b,v,w = 0,1,2,P
        for j in range(1,6):
            a,b = b,P*b-Q*a
            v,w = w,P*w-Q*v
            primes.update(factorint(abs(a*v)))
        for p in primes-{2}:
            p = int(p)
            largest = max(p,largest)
            for m in (n,n*p,2*n):
                assert pow(residue(P,Q,m,p,1),(p-1)//2,p)==1,(P,Q,m,p)
                count+=1
    print('earlier-prime checks, largest prime:',count,largest)


if __name__ == '__main__':
    branch()
    progression()
    earlier()
