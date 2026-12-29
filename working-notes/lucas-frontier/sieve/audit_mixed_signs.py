"""Finite identity checks for mixed-signs.md. Python 3.10+ and SymPy."""
from fractions import Fraction
from math import gcd, isqrt, prod
from functools import cache
from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, mobius

x = Symbol("x")


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


@cache
def data(m):
    # Recover the trace polynomial from its reciprocal polynomial.
    f = Poly(cyclotomic_poly(m, x), x)
    r = f.degree() // 4
    S, T, R = Poly(2, x), Poly(x, x), Poly(f.nth(2*r), x)
    for i in range(1, 2*r+1):
        R += T * f.nth(2*r+i)
        S, T = T, T * x - S
    # X^(2r) R(1/X-2)
    coeff = [int(a) for a in R.shift(-2).all_coeffs()]
    assert coeff[0] == 1 and coeff[1] % 2
    c = [Fraction(1)]
    for i in range(1, 3*r+3):
        target = coeff[i] if i <= 2*r else 0
        c.append((Fraction(target)-sum(c[j]*c[i-j] for j in range(1, i)))/2)
        assert v2(c[i].numerator) - v2(c[i].denominator) == i.bit_count()-2*i
    return [int(a) for a in R.all_coeffs()], coeff


@cache
def lucas(P, Q, j):
    a, b = 0, 1
    for _ in range(j):
        a, b = b, P*b - Q*a
    return a


def check(P, Q, n):
    k = v2(n)
    m = prod(q for q in factorint(n) if q != 2)
    s = n//m//(2 if k else 1)
    V = 2*lucas(P, Q, s+1) - P*lucas(P, Q, s)
    D = V*V if not k else V*V - 4*Q**s
    M = (-1 if k else 1)*Q**s
    trace, coeff = data(m)
    r = (len(trace)-1)//2
    assert s >= 2*r or (n, P, Q) == (15, 12, -1)
    assert M < 0 and gcd(D, M) == 1
    u = sum(trace[2*i]*D**(r-i)*M**i for i in range(r+1))
    v = sum(trace[2*i+1]*D**(r-1-i)*M**i for i in range(r))
    C = u*u-D*M*v*v
    assert u % 2 and gcd(u, C) == 1 and C % 2
    assert C == sum(a*M**i*D**(2*r-i) for i, a in enumerate(coeff))
    assert C == prod(Fraction(lucas(P, Q, j))**int(mobius(n//j)) for j in divisors(n))
    off = C
    for q in factorint(n):
        while off % q == 0:
            off //= q
    assert isqrt(off)**2 != off
    return D, M, r


if __name__ == "__main__":
    assert __debug__
    assert check(1, -4, 75) == (10201, -1024, 2)
    assert check(12, -1, 15) == (144, -1, 2)
    count = 2
    for P, Q in [(1, -4), (3, -8), (2, -1), (4, -9), (2, -441), (5, -36)]:
        for n in [75, 147, 225, 375, 441, 1089, 1225, 11025]:
            check(P, Q, n)
            count += 1
    for P, Q in [(7, 8), (9, 8)]:
        for m in [15, 21, 33, 35, 105]:
            check(P, Q, 64*m)
            count += 1
    print("Cyclotomic and off-index checks", count)
    print("Odd supports", data.cache_info().currsize)
