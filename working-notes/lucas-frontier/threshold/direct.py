"""Check the published exceptions and sample both parities in the D family."""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import re


def recurrence(P, Q, limit):
    U = [0, 1]
    for _ in range(2, limit + 1):
        U.append(P * U[-1] - Q * U[-2])
    return U


def new_part(P, Q, n, U):
    a = abs(U[n])
    assert a
    for old in [P * P - 4 * Q] + U[1:n]:
        while (g := gcd(a, old)) > 1:
            a //= g
    return a


exceptions = set()
for row in Path(__file__).with_name("large.txt").read_text().splitlines()[:-1]:
    n, P, Q, expected = map(int, re.findall(r"-?\d+", row))
    a = new_part(P, Q, n, recurrence(P, Q, n))
    assert a == expected == isqrt(a) ** 2
    exceptions.add((n, P, Q))
assert len(exceptions) == 18
print("Exceptions confirmed", sorted(Counter(n for n, _, _ in exceptions).items()))

counts = Counter()
for D in range(5, 66, 4):
    if any(D % (r*r) == 0 for r in range(2, isqrt(D) + 1)):
        continue
    for h in (1, 3, 5):
        Q = h*h*D
        for P in range(4, 129, 4):
            if gcd(P, Q) > 1 or P*P <= 4*Q:
                continue
            U = recurrence(P, Q, 250)
            for n in range(D, 251, D):
                if n <= 5:
                    continue
                a = new_part(P, Q, n, U)
                assert a != isqrt(a)**2, (P, Q, n)
                counts["odd" if n % 2 else "even"] += 1
print("Nonsquare-coefficient tests passed", dict(counts))
