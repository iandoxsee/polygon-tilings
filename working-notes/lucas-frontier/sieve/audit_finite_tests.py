"""Exact checks for finite-tests.md. Python 3, no extra dependencies."""
from fractions import Fraction as F
from math import gcd, factorial, isqrt

q = 3623


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def qr(n, p):
    return pow(n, (p-1)//2, p) == 1


def check_residues():
    count = 0
    for p in range(3, 10000, 2):
        if p == q or not prime(p):
            continue
        if qr(p, q):
            target, r = 0, 1
        else:
            target = 2
            if p % 4 == 3:
                r = 1
            elif p % 8 == 5:
                r = next(r for r in range(1, p) if (r*r+1) % p == 0)
            else:
                assert p % 8 == 1
                a = next(a for a in range(p)
                         if qr(a*a-1, p) and pow(a*a-2, (p-1)//2, p) == p-1)
                r = next(r for r in range(1, p) if (r*r-2*a*r+1) % p == 0)
        a = (r+pow(r,-1,p))*pow(2,-1,p) % p
        assert qr((target-a*a)*pow(q,-1,p), p)
        count += 1
    print("local choices", count)


def atan_bounds(d):
    # The first 40 terms end with a negative term.
    low = sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(40))
    return low, low+F(1,81*d**81)


def sin_bounds(x):
    assert 0 < x < 1
    low = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(10))
    return low, low+x**21/factorial(21)


def example():
    u,v,c = 1000007513,1000216103,36124110606616921
    assert all(map(prime, (u,v,q,1811,151)))
    assert (u % q, v % q) == (1545,1) and qr(1545,q)
    z,A,D = 2*u*v,u*u+v*v,u*u-v*v
    P,Q = 2*z,A*A+q*c*c
    assert gcd(P,Q) == gcd(A*D,c) == 1
    assert P*P-4*Q == -4*(D*D+q*c*c)
    assert (P*P-2*Q) % q == 0 and P*Q % q
    assert (P**3-3*P*Q) % 5 == 0 and not qr(5,q)
    assert P*Q*(P*P-4*Q) % 5
    # Machin's identity brackets pi. 1-2z^2/Q = sin(2 theta - pi/2).
    a,b = atan_bounds(5)
    d,e = atan_bounds(239)
    lo,hi = 16*a-4*e,16*b-4*d
    eps = F(1,10**6*q**3)
    x = 1-F(2*z*z,Q)
    assert sin_bounds(hi*(F(48,1811)-2*eps))[1] < x
    assert x < sin_bounds(lo*(F(48,1811)+2*eps))[0]
    print("angle bound through b=3, obstruction at 5", P,Q)


def angles():
    R = (q+1)//8
    slopes = sorted({d for d in range(1,q,2)
                     if (q-1)%(2*d)==0 or (q+1)%(2*d)==0})
    assert slopes == [1,3,151,453,1811]
    eps = F(1,10**6)
    for d in slopes:
        assert F(24*d,1811)%2 + eps*d < F(1,4)
    delta = F(96,1811)
    for r in range(1,2*R+1):
        if (2*R)%r == 0:
            assert 4*r*eps < (r*delta)%2 < F(1,2)-4*r*eps
    assert delta-4*eps > F(1,20)
    x = R*delta-24
    assert x == F(24,1811) and (q-1)*x == 48
    print("angle margins and jump", (q-1)*x)


if __name__ == '__main__':
    check_residues()
    example()
    angles()
