"""Finite checks for lehmer-even.md. Python 3.10+, SymPy."""
from math import gcd, isqrt, prod
from itertools import product
from fractions import Fraction
from functools import cache
from sympy import factorint, mobius
from sympy.external.ntheory import jacobi


def H(r, d):
    return int(2*pow(r, -1, d) > d)


def table(A, t, limit):
    vals = [0, 1, 1, A-t, A-2*t]
    while len(vals) <= limit:
        vals.append((A-2*t)*vals[-2]-t*t*vals[-4])
    assert all(x > 0 and x % 2 == 1 for x in vals[1:])
    return vals


N = 110
ds = {n: [d for d in range(1, n+1) if not n % d] for n in range(1, N+1)}
mu = {n: int(mobius(n)) for n in ds}


@cache
def calc(n, r):
    return sum(mu[n//d]*H(r, d) for d in ds[n] if d > 2) % 2


def cyclo(w, n):
    return prod(Fraction(w[d])**mu[n//d] for d in ds[n])


def run():
    odd = even = powers = total = 0
    fails = set()
    for A, t in product(range(1, 65, 2), range(-26, 27, 4)):
        if gcd(A, t) > 1 or A <= 4*t:
            continue
        k = (A % 4 == 3)
        w = table(A, t, N)
        total += 1
        C = [1]*(N+1)
        for n in range(3, N+1):
            den = prod(C[d] for d in ds[n][:-1])
            assert not w[n] % den
            C[n] = w[n]//den
            off = C[n]
            for q in factorint(n):
                while off % q == 0:
                    off //= q
            if isqrt(off)**2 == off:
                fails.add(n)
                assert n in [3, 4, 6, 8], (A, t, n)
            if n % 4 == 2:
                assert C[n] == cyclo(table(A-4*t, -t, n//2), n//2)
                continue
            for r in range(3, 42, 2):
                if gcd(r, n) > 1:
                    continue
                norm = w[r]*pow(t, -(r-1)//2, w[n]) % w[n]
                if n % 2:
                    assert jacobi(norm, w[n]) == (-1)**H(r, n)*jacobi(r, n)**k
                    odd += 1
                    sign = prod(jacobi(r, d) for d in ds[n] if mu[n//d])
                    assert jacobi(norm, C[n]) == (-1)**calc(n, r)*sign**k
                elif n > 4:
                    target = (-1)**calc(n, r)
                    if n & (n-1) == 0:
                        target *= jacobi(2, r)**k
                        powers += 1
                    assert jacobi(C[n], w[r]) == target, (A,t,r,n,C[n],target)
                    even += 1
    print("Real Lehmer pairs:", total)
    print("Odd reciprocity and factor checks:", odd)
    print("Even factor checks, including powers of two:", even, powers)
    print("Failure indices encountered:", sorted(fails))
    assert fails == {3, 4, 6, 8}
    assert table(31, 6, 8)[8] == 19*17**2


if __name__ == "__main__":
    assert __debug__
    run()
