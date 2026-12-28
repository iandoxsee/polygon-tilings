"""Additional curves in eleven.md. Requires local.py in the same directory."""

import local as f
from local import A, F
from math import prod


def setup():
    global zero, one, u, R
    f.degree = 5
    f.rel = (-1, -3, 3, 4, -1)
    f.zero = zero = A(0)
    f.one = one = A(1)
    u = A(0, 1)
    R = [2 * one, u]
    for j in range(4):
        R.append(u * R[-1] - R[-2])


def run(n, k, t, p, M):
    f.p, f.m, f.M = p, p**2, M
    assert M % p and p in (5, 7)
    assert k == (4 if n == 22 and not t else 3)
    roots = (
        [
            A(1, 1, -2, -1, 1),
            A(12, -5, -13, 2, 3),
            A(3, 11, 5, -4, -2),
            A(-2, -5, 11, 1, -3),
            A(1, -2, -1, 2, 1),
        ]
        if n == 11
        else [
            x * F(1, 11)
            for x in [
                A(5, 1, 2, 3, 1),
                A(4, 3, -5, -2, 3),
                A(3, -17, 21, 4, -6),
                A(34, -13, -37, 5, 9),
                A(9, 26, 19, -10, -7),
            ]
        ]
    )
    for j, x in enumerate(roots):
        assert x * (2 + (1 if n == 11 else -1) * R[j + 1]) == one
    a, b, d = roots[0], roots[1], roots[k - 1]
    T = one * 11**t
    f.P = P = T * (b + d - 2 * a)
    f.Q = Q = T * T * (a - b) * (a - d)
    known = {}
    extra = []
    if n == 11:
        if t:
            known[F(-1, 4)] = A(253, 220, -44, -66, -22) * F(1, 8)
        else:
            known[F(0)] = A(-1, 3, 3, -1, -1)
            extra = [(A(-1, 0, -1, 0, 1), A(-4, 1, 5, -1, -2))]
    else:
        if t:
            known = {
                F(0): A(-11, 11, 33, -11, -11),
                F(-1, 4): A(-11, 0, 44, -22, -22) * F(1, 8),
            }
        else:
            extra = [(b, A(-1, -9, 15, 6, -9) * F(1, 11))]
    pts = [(T * (x + a), y) for x, y in known.items()]
    for x, y in extra + pts:
        assert y * y == x * (x * x + P * x + Q)
    extra += pts[:1]
    assert len(set(roots)) == 5
    for x in range(1, 14):
        assert (1 if n == 11 else 11) * prod(x + z for z in roots) == A(f.lucas_factor(n, x))
    f.a, f.T, f.known, f.extra = a, T, known, extra
    f.check_disks(n, t, roots, 2 if n == 11 and not t else 1)


def check():
    setup()
    for row in [
        (11, 3, 0, 5, 3088),
        (11, 3, 1, 5, 3088),
        (22, 4, 0, 5, 3104),
        (22, 3, 1, 5, 3024),
        (11, 3, 0, 7, 16740),
        (11, 3, 1, 7, 16740),
        (22, 4, 0, 7, 16960),
        (22, 3, 1, 7, 16972),
    ]:
        run(*row)
    print("All four curves passed at both primes.")


if __name__ == "__main__":
    check()
