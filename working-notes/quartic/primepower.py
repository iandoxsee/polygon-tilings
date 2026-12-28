"""Disk checks for prime and twice-prime indices. See paired.md."""

import local as f
from local import A, F
from paired import roots_of_square
from math import prod

assert __debug__


def run(q, n, t, k, p, M):
    f.degree = (q - 1) // 2
    f.rel = {17: (-1, 4, 10, -10, -15, 6, 7, -1), 19: (-1, -5, 10, 20, -15, -21, 7, 8, -1)}[q]
    f.p, f.m, f.M = p, p * p, M
    assert M % p and all(pow(p, i, q) not in (1, q - 1) for i in range(1, f.degree))
    f.one = one = A(1)
    f.zero = A(0)
    u = A(0, 1)
    R = [2 * one, u]
    for j in range(f.degree - 1):
        R.append(u * R[-1] - R[-2])

    # Compute inverses of 2 +/- R_i exactly using polynomial division.
    def inverse_at(z):
        # z is conjugate to the generator u. Evaluate (g(z)-g(s))/(z-s).
        s = -2 if n == 1 else 2
        coeff = [-i for i in f.rel] + [1]
        g = sum(a * s**j for j, a in enumerate(coeff))
        # Instead use synthetic division at s.
        b = [1]
        for a in reversed(coeff[1:-1]):
            b.append(a + b[-1] * s)
        h = one
        for a in b[1:]:
            h = h * z + a
        ret = h * F(-1 if n == 1 else 1, g)
        assert ret * (2 + (z if n == 1 else -z)) == one
        return ret

    roots = list(map(inverse_at, R[1:]))
    for x in range(1, q + 2):
        assert (1 if n == 1 else q) * prod(x + r for r in roots) == A(
            f.lucas_factor(n * q, x)
        )
    T = (2 - u) if t else one
    a, b, d = roots[0], roots[1], roots[k - 1]
    f.a, f.T = a, T
    f.P = P = T * (b + d - 2 * a)
    f.Q = Q = T * T * (a - b) * (a - d)
    known = {}
    extra = []
    if q == 17:
        if n == 1 and t == 0:
            known[F(0)] = A(-2, -6, 1, 5, 0, -1)
            extra = [
                (A(-3, -8, -3, 26, 6, -18, -1, 3), A(6, 83, 41, -227, -52, 148, 10, -25))
            ]
        if n == 1 and t:
            known[F(-1, 4)] = A(-79, 369, -20, -546, 57, 245, -13, -34) * F(1, 8)
        if n == 2 and not t:
            extra = [
                (
                    A(1, -1, -7, -1, 9, 4, -2, -1),
                    A(35, -131, -475, 87, 628, 172, -142, -53) * F(1, 17),
                )
            ]
        if n == 2 and t:
            known = {
                F(0): A(-1, 1, 9, -9, -6, 6, 1, -1),
                F(-1, 4): A(-1, 5, 12, -22, -7, 13, 1, -2) * F(1, 8),
            }
    if q == 19:
        if n == 1 and not t:
            known[F(0)] = A(-2, 7, 10, -14, -15, 7, 7, -1, -1)
        if n == 1 and t:
            known[F(-1, 4)] = A(-163, 128, 696, -182, -797, 70, 331, -9, -44) * F(1, 8)
        if n == 2 and not t:
            extra = [
                (
                    A(2, -27, 33, 100, -53, -51, 27, 7, -4) * F(1, 19),
                    A(-5, 1, 60, -60, -105, 42, 56, -8, -9) * F(1, 19),
                )
            ]
        if n == 2 and t:
            known = {
                F(0): A(-1, 1, 9, -9, -6, 6, 1, -1),
                F(-1, 4): A(-1, -2, 12, -8, -7, 6, 1, -1) * F(1, 8),
            }
    pts = [(T * (x + a), y) for x, y in known.items()]
    for x, y in extra + pts:
        assert y * y == x * (x * x + P * x + Q)
    f.known, f.extra = known, extra + pts[:1]
    rank = 2 if (q, n, t) == (17, 1, 0) else 1
    f.check_disks(q * n, t, roots, rank, sqrt=roots_of_square)


rows = [
    (17, 1, 0, 3, 5, 390148),
    (17, 1, 1, 5, 5, 390064),
    (17, 2, 0, 7, 5, 391044),
    (17, 2, 1, 3, 5, 389728),
]
rows += [
    (19, 1, 0, 3, 3, 19616),
    (19, 1, 1, 6, 3, 19772),
    (19, 2, 0, 3, 3, 19856),
    (19, 2, 1, 3, 3, 19856),
]


def check():
    for row in rows:
        run(*row)


if __name__ == "__main__":
    check()
