"""Check the cancellation in lucas-corners.md directly on Lehmer recurrences."""
from itertools import product
from math import gcd, prod
from pathlib import Path
from random import Random
from runpy import run_path

base = run_path(str(Path(__file__).with_name("lucas-check.py")))
field, lehmer, prime = (base[key] for key in ("field", "lehmer", "prime"))
rng = Random(943729)


def changes(a):
    r = len(a)
    if max(a) == 1:
        return a, [[int(i == j) for i in range(r)] for j in range(r)]
    assert a[0] == min(x for x in a if x >= 2)
    c = (a[0]-1,) + a[1:]
    rows = []
    for i in range(1, r):
        row = [0]*r
        row[0], row[i] = 1-a[i], (a[0]-1 if a[i] > 1 else 1)
        rows.append(row)
    for w in (a[1], a[1]-1):
        rows.append([-w, a[0]] + [0]*(r-2))
    return c, rows


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def corners(a):
    return list(product(*[(j-1, j) for j in a]))


def check_vectors():
    total = 0
    for r in range(2, 6):
        for a in product(range(1, 7), repeat=r):
            if max(a) > 1 and a[0] != min(j for j in a if j > 1):
                continue
            c, rows = changes(a)
            assert len(rows) <= r+1 and all(dot(v, c) > 0 for v in rows)
            assert sum(dot(v, c) for v in rows) <= 4*sum(a)
            assert [b for b in corners(a) if all(dot(v, b) for v in rows)] == [c]
            total += 1
    return total


def monomial(x, b):
    return prod(u**j for u, j in zip(x, b))


def check(A, Q, k):
    ell, R, s, g, gamma, zeta = field(A, Q, k)
    M = ell-1
    F = lehmer(A, Q, M+1, ell)
    assert F[M:] == [0, 1]
    T = next(x for x in range(2, R) if prime(x) and s % x)
    proper = total = 0
    for a in [(1, 1), (2, 1), (3, 4), (4, 6), (3, 1, 5), (2, 3, 1, 4),
              (3, 4, 6), (1, 1, 1, 1), (6, 10)]:
        c, rows = changes(a)
        d = gcd(R-1, *c)
        indices = [(b, (-1)**(sum(a)-sum(b))) for b in corners(a)]
        for _ in range(12):
            u = [rng.randrange(s) for j in a]
            x = [rng.randrange(1, R) for j in a]
            z = monomial(x, c) % R
            assert pow(z, (R-1)//d, R) == 1
            G = pow(gamma, monomial(u, c), ell)
            left = right = 1
            for mask in product([0, 1], repeat=len(rows)):
                v = [dot(mask, col) for col in zip(*rows)]
                lifted = [b+s*((j*pow(T, e, R)-b)*pow(s, -1, R) % R)
                          for b, j, e in zip(u, x, v)]
                ratio = 1
                for b, sign in indices:
                    term = F[monomial(lifted, b) % M]
                    assert term
                    ratio = ratio*pow(term, sign, ell) % ell
                sign = (-1)**(len(rows)-sum(mask))
                left = left*pow(ratio, sign*(-1)**(sum(a)-sum(c)), ell) % ell
                isolated = (G*pow(zeta, z*pow(T, dot(v, c), R), ell)-1) % ell
                assert isolated
                right = right*pow(isolated, sign, ell) % ell
            assert pow(left, M//k, ell) == pow(right, M//k, ell)
            total += 1
            proper += int(d > 1)
    return total, proper


if __name__ == "__main__":
    assert __debug__
    print("vector systems", check_vectors())
    answers = [check(A, Q, k) for A, Q in
               [(4, -1), (1, -1), (1, 2), (-3, 2), (5, -2), (16, -4)]
               for k in (2, 3, 4, 5, 7)]
    print("identities", sum(a for a, b in answers))
    print("proper subgroup cases", sum(b for a, b in answers))
