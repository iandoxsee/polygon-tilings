"""Finite arithmetic check of the norm test, without factoring large integers."""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
LIMIT = 3000
pell = [0, 1]
for i in range(2, LIMIT + 1):
    pell.append(2 * pell[-1] + pell[-2])
primitive = pell.copy()
divisors = [[] for _ in primitive]
for d in range(2, LIMIT + 1):
    for m in range(d, LIMIT + 1, d):
        divisors[m].append(d)
        if m != d:
            primitive[m], rem = divmod(primitive[m], primitive[d])
            assert rem == 0


def strip(x, y):
    while (g := gcd(x, y)) > 1:
        x //= g
    return x


def square(x):
    return isqrt(x)**2 == x


tested = 0
for n in range(2, LIMIT + 1):
    prime_power = strip(n, divisors[n][0]) == 1
    if not (prime_power or strip(n, 6) == 1 or strip(n, 10) == 1):
        continue
    tested += 1
    exceptions = {m for m in divisors[n] if m > 2
                  and square(strip(primitive[m], 2*n))}
    expected = set()
    if n % 12 == 0:
        expected.add(4)
    if n % 7 == 0:
        expected.add(7)
    assert exceptions == expected, (n, exceptions)
    remaining = [j for j in range(1, (n+1)//2) if n//gcd(n, j) in exceptions]
    assert len(remaining) == (3 if n % 7 == 0 else len(expected))
    if n % 7 == 0:
        assert n % 2 == 1
assert primitive[7] == 13**2 and primitive[30] == 31**2
print(f"Dominoes: norm test passed for all {tested} covered n through {LIMIT}")
