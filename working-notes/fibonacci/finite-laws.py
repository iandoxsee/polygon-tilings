"""Exact arithmetic cross-checks for the elementary supplement. Python 3.10+."""
from fractions import Fraction
from functools import cache
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def saw(v, a):
    """Return 2v A(a/v), including the convention at integers."""
    return 2 * (a % v) - v if a % v else 0


@cache
def delta(v, c, d):
    return Fraction(sum(saw(v, c*i) * (saw(v, d*i) - saw(v, 2*d*i))
                        for i in range(v)), 4*v)


def four(c, d):
    return [(c, d), (d, c), (c-d, d), (c-d, c)]


def signed(values):
    a, b, c, d = values
    return a + b + c - d


def divisors(k):
    # Möbius weights by subtracting all proper divisor weights.
    mu = {1: 1}
    for z in range(2, k+1):
        if k % z == 0:
            mu[z] = -sum(m for j, m in mu.items() if z % j == 0)
    return [(k//z, m) for z, m in mu.items() if m]


def totals(k, c, d, weights):
    return sum(k*m*delta(v, c % v, d % v) for v, m in weights)


def weighted(k, c, d, weights):
    return sum(k*(k//v)*m*delta(v, c % v, d % v) for v, m in weights)


print("F at level 21", [int(totals(21, c, d, divisors(21))) for c, d in four(3, 1)])
raw = pairs = floors = 0
for k in range(1, 76, 2):
    weights = divisors(k)
    for c in range(k):
        for d in range(k):
            values = [delta(k, a % k, b % k) for a, b in four(c, d)]
            assert 24*signed(values) == 2*gcd(k, c-d)**2 - gcd(k, c)**2 - gcd(k, d)**2
            raw += 1
            if len(weights) < 4 or gcd(c, d, k) != 1:
                continue
            f = [totals(k, a, b, weights) for a, b in four(c, d)]
            assert all(z % 2 == 0 for z in f) and signed(f) % 8 == 0
            assert sum(z//2 for z in f) % 2 == 0
            pairs += 1
    if len(weights) < 4 or k % 9 in (3, 6):
        continue
    for c in range(-2*k+1, 2*k, 2):
        if c % k == 0 or c % 3 == 0:
            continue
        w = [weighted(k, c, j, weights) for j in (1, 3)]
        jbit = sum(c*i//k for i in range(k) if k < 6*i and 2*i < k and gcd(k, i) == 1)
        assert all(z % 2 == 0 for z in w)
        assert (sum(w)//2 - jbit) % 2 == 0
        floors += 1
print("Odd levels through 75")
print("Exact four-term identities including nonprimitive pairs", raw)
print("Primitive pairs at levels with at least two primes", pairs)
print("Odd signed floor-sum comparisons in the two branches", floors)
