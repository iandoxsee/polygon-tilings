"""Local calculations for 21 and 42. Run beside local.py."""

from fractions import Fraction as F
from math import prod
import local as f
from local import A

assert __debug__


def modpow(x, n):
    z = f.one
    while n:
        if n % 2:
            z = z * x % f.p
        x = x * x % f.p
        n //= 2
    return z


def roots_of_square(x):
    """All roots in a finite field by separating the 2-primary part of its order."""
    h = f.p**f.degree - 1
    s = 1
    while h % 2 == 0:
        h //= 2
        s *= 2
    if modpow(x, h * s // 2) != f.one:
        return []
    for j in range(f.p):
        a = modpow(A(j, 1), h)
        if modpow(a, s // 2) != f.one:
            break
    assert modpow(a, s // 2) == (-f.one) % f.p
    z = modpow(x, (h + 1) // 2)
    for i in range(s):
        if z * z % f.p == x:
            return [z, -z % f.p]
        z = z * a % f.p
    raise AssertionError("square root missing")


def setup(n, t):
    f.degree = 6
    f.rel = (-1, 8, -8, -6, 6, 1)
    f.one = one = A(1)
    f.zero = A(0)
    u = A(0, 1)
    R = [2 * one, u]
    for _ in range(9):
        R.append(u * R[-1] - R[-2])
    indices = [1, 2, 4, 5, 8, 10]
    raw = (
        [
            [0, 4, -6, 0, 3, -1],
            [56, -70, -42, 49, 7, -8],
            [2, -15, 23, -4, -6, 2],
            [7, -49, 23, 54, -7, -11],
            [-16, 108, 17, -74, -3, 12],
            [-1, 22, -15, -25, 6, 6],
        ]
        if n == 21
        else [
            [0, 4, -2, -4, 1, 1],
            [0, 2, -2, -1, 1, 0],
            [14, -17, -11, 12, 2, -2],
            [-3, 25, 5, -18, -1, 3],
            [4, -8, 3, 2, -1, 0],
            [1, -6, 7, 9, -2, -2],
        ]
    )
    roots = [A(*r) for r in raw]
    for i, r in zip(indices, roots):
        assert r * (2 + (1 if n == 21 else -1) * R[i]) == one
    for x in range(1, 24):
        assert prod(x + r for r in roots) == A(f.lucas_factor(n, x))
    B = 2 - u
    D = A(2, -6, 4, 5, -1, -1)
    assert (2 * D - 7) ** 2 == 21 * one
    T = {1: one, 2: B, 4: D}[t]
    twists = [T] * 6 if t != 4 else [B * D, D, B * D, B * D, D, D]
    a, b, d = [roots[i] for i in ([0, 1, 2])]
    f.a, f.T = a, T
    f.P = P = T * (b + d - 2 * a)
    f.Q = Q = T * T * (a - b) * (a - d)
    known = {}
    extra = []
    if n == 21:
        if t == 1:
            known[F(0)] = A(3, -4, -5, 5, 1, -1)
        if t == 2:
            known[F(-1, 4)] = A(-14, 76, -95, 16, 25, -9) * F(1, 8)
    else:
        if t == 1:
            extra = [(A(-1, 6, -4, -5, 2, 1), A(-1, 0, -3, 7, 2, -3))]
        if t == 2:
            known = {F(0): A(4, -6, 0, 3, -1), F(-1, 4): A(2, -4, -3, 4, 1, -1) * F(1, 8)}
        if t == 4:
            extra = [(A(-3, 10, 0, -6, 1, 1), A(7, -7, -14, 21, 7, -7))]
    pts = [(T * (x + a), y) for x, y in known.items()]
    for x, y in extra + pts:
        assert y * y == x * (x * x + P * x + Q)
    f.known, f.extra = known, extra + pts
    return roots, twists


def run(n, t, p, M):
    roots, twists = setup(n, t)
    f.p, f.m, f.M = p, p * p, M
    assert M % p and p in (11, 19, 23, 31)
    assert all(pow(p, i, 21) not in (1, 20) for i in range(1, 6))
    f.check_disks(n, t, roots, 2 if (n, t) == (42, 2) else 1, twists, roots_of_square)


rows = [
    (21, 1, 11, 1773620),
    (21, 2, 11, 1773620),
    (42, 1, 19, 47050704),
    (42, 2, 19, 47050704),
    (42, 4, 11, 1771904),
]


def check():
    for row in rows:
        run(*row)
    print("All five positive-rank tests for 21 and 42 passed.")


if __name__ == "__main__":
    check()
