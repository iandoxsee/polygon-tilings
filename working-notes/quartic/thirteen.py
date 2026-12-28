"""Local calculations for 13 and 26. Run beside local.py."""

import local as f
from local import A, F
from math import prod


def run(n, t, p, M):
    f.degree = 6
    f.rel = (1, -3, -6, 4, 5, -1)
    f.zero = A(0)
    f.one = one = A(1)
    f.p, f.m, f.M = p, p**2, M
    assert p == 7 and M % p
    u = A(0, 1)
    R = [2 * one, u]
    for j in range(5):
        R.append(u * R[-1] - R[-2])
    coords = (
        [
            [1, -2, -2, 3, 1, -1],
            [15, 14, -17, -14, 4, 3],
            [-1, 4, 13, 5, -4, -2],
            [-2, 8, 9, -13, -2, 3],
            [6, -25, 1, 21, -1, -4],
            [2, 1, -4, -2, 2, 1],
        ]
        if n == 13
        else [
            [7, 2, -2, 1, 3, 1],
            [5, -6, -7, 10, 4, -3],
            [21, -72, 7, 55, -4, -10],
            [50, 44, -57, -43, 14, 9],
            [6, 37, 15, -53, -3, 12],
            [2, -5, 44, 30, -14, -9],
        ]
    )
    e = 1 if n == 13 else 13
    roots = [A(*v) * F(1, e) for v in coords]
    for i, r in enumerate(roots, 1):
        assert r * (2 + (1 if n == 13 else -1) * R[i]) == one
    k = 4 if n == 13 and t else 3
    a, b, d = roots[0], roots[1], roots[k - 1]
    T = 2 - u if t else one
    f.P = P = T * (b + d - 2 * a)
    f.Q = Q = T * T * (a - b) * (a - d)
    known = {}
    extra = []
    if n == 13:
        if t:
            known[F(-1, 4)] = A(15, -34, -65, 81, 15, -20) * F(1, 8)
        else:
            known[F(0)] = A(-2, -3, 4, 4, -1, -1)
    else:
        if t:
            known = {F(0): A(0, -3, 3, 1, -1), F(-1, 4): A(1, -4, 3, 1, -1) * F(1, 8)}
        else:
            extra = [(A(0, 1, 2, -3, 0, 1), A(9, -29, -62, 109, 2, -34) * F(1, 13))]
    pts = [(T * (x + a), y) for x, y in known.items()]
    for x, y in extra + pts:
        assert y * y == x * (x * x + P * x + Q)
    extra += pts[:1]
    assert len(set(roots)) == 6
    for x in range(1, 15):
        assert e * prod(x + z for z in roots) == A(f.lucas_factor(n, x))
    f.a, f.T, f.known, f.extra = a, T, known, extra
    f.check_disks(n, t, roots, 1)


def check():
    for row in [
        (13, 0, 7, 117296),
        (13, 1, 7, 117000),
        (26, 0, 7, 117752),
        (26, 1, 7, 117548),
    ]:
        run(*row)
    print("All four sextic disk computations passed.")


if __name__ == "__main__":
    check()
