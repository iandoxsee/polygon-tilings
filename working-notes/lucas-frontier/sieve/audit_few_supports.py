"""Prefix calculations and a finite martingale/Fourier test. Python 3.9+."""
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random

assert 0.4999+2*log(0.5001/0.39) < 0.998
assert 1-0.4*log(111/11) > 0.07
a = F(100, 11)
u = F(161, 61)
b = 0
for j in range(1, 15):
    b += max(a*b+1, u)
    assert b == (1+a)**(j-1)*(u+1/a)-1/a
    if j <= 3:
        print(j, "primes: exponent", 1-1/b, float(1-1/b))

rng = Random(4451)
for k in range(1, 16):
    for trial in range(300):
        h = sorted(rng.randrange(1, 10**9) for _ in range(k))
        cost = (1+a)**(k-1)*(u+1/a)-1/a
        T = F(sum(h)-1)/cost
        good = [j for j in range(k) if h[j] > max(a*sum(h[:j])+T, u*T)]
        assert good
        for j in good:
            y = max(a*sum(h[:j]), (u-1)*T)
            assert y*F(61, 100) >= T and h[j]-y > T
print("Prefix splits: 4500")

# Arbitrary scores on two coordinates with shared s. Center on units.
s = 6
periods = [7, 13, 17]
assert [s*p+1 for p in periods] == [43, 79, 103]
seen = set()
for p in periods:
    for h in range(1, p):
        assert F(h, p) not in seen
        seen.add(F(h, p))
    f = [[rng.randrange(2) if x*y else 0 for y in range(p)] for x in range(p)]
    total = sum(map(sum, f))
    for x in range(1, p):
        for y in range(1, p):
            f[x][y] -= F(total, (p-1)**2)
    g = [[f[(1+s*u)%p][(5+s*v)%p] for v in range(p)] for u in range(p)]
    first = [F(sum(row), p) for row in g]
    assert sum(first) == 0
    second = [[t-m for t in row] for row, m in zip(g, first)]
    for row in [first]+second:
        assert sum(row) == 0
        coeffs = [sum(row[i]*exp(-2j*pi*h*i/p) for i in range(p))/p for h in range(p)]
        assert abs(coeffs[0]) < 1e-10
        assert sum(abs(z)**2 for z in coeffs) <= 4+1e-10
        for i in range(p):
            assert abs(row[i]-sum(coeffs[h]*exp(2j*pi*h*i/p) for h in range(1,p))) < 1e-10
    assert all(first[i]+second[i][j]==g[i][j] for i,j in product(range(p),repeat=2))
print("Separated frequencies:", len(seen))
