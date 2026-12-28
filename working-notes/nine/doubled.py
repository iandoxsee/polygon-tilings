"""Checks for doubled.md. Run with Python 3.10+ alongside check.py."""

from fractions import Fraction as F
from itertools import product
import check as q

assert __debug__


def powers(gens):
    choices = [q.one]
    for g in gens:
        choices += [x * g for x in choices]
    return choices


def verify_cubic(f):
    """Sections 3-4. Work in a power basis with integral multiples of X."""
    h = q.field(f)
    k, a = h * h - 2, 4 - h * h
    r, t = a * (1 + h) ** 2, a * (1 - h) ** 2
    sq = q.unit_set()
    p = 7 if f == 7 else 3

    def dy(x):
        v, u = q.dyadic(x)
        return v % 2, min((u * w) % 8 for w in sq)

    def norm(x):
        a, b, c = x
        d, e, f = x * h
        g, j, i = x * h * h
        return a * (e * i - f * j) + b * (f * g - i * d) + c * (d * j - g * e)

    def odd(x):
        n = norm(x)
        assert n
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v % 2, pow(n, p // 2, p)

    def image(gens, local):
        cols = [(q.one, q.one)]
        for u, v in gens:
            cols += [(x * u, y * v) for x, y in cols]
        S = {(local(x), local(y)) for x, y in cols}
        assert len(S) == 2 ** len(gens)
        return S

    oddset = image([(q.one, a), (-a, r * (r - t))], odd)
    samples = (
        [(h * h, 1), (h - 1, 1), (-3 * q.one, 1), (h - 2, 1), (h - 2, 4)]
        if f == 7
        else [
            (h * h, 4),
            (-3 * q.one, 1),
            (-3 * h * h, 1),
            (1 - h + h * h, 1),
            (-2 + h - 2 * h * h, 1),
        ]
    )
    for x, den in samples:
        assert dy(x * (x + r * den) * (x + t * den)) == dy(q.one)
    evenset = image([(x, x + r * den) for x, den in samples], dy)

    # Three exact isolating intervals, one sign change in each.
    def value(coeffs, x):
        return sum(c * x**i for i, c in enumerate(coeffs))

    polynomial = tuple(-x for x in q.rel) + (1,)
    intervals = [
        (F(i, 1000), F(i + 1, 1000))
        for i in range(-2000, 2000)
        if value(polynomial, F(i, 1000)) * value(polynomial, F(i + 1, 1000)) < 0
    ]
    assert len(intervals) == 3

    def signs(x):
        bound = abs(x[1]) + 4 * abs(x[2])
        for l, u in intervals:
            assert abs(value(x, l)) > bound * (u - l)
        return tuple(value(x, l) > 0 for l, u in intervals)

    # The sign of r-t is the sign of h since r-t=4Ah.
    first = powers([-q.one, h, k, a])
    second = first + [2 * x for x in first]
    sg = {x: signs(x) for x in second}
    pairs = [
        (x, y)
        for x in first
        for y in second
        if sg[y] == tuple(s or v for s, v in zip(sg[h], sg[x]))
    ]
    assert len(pairs) == 64
    pairs = [(x, y) for x, y in pairs if (odd(x), odd(y)) in oddset]
    assert len(pairs) == 16
    pairs = [(x, y) for x, y in pairs if (dy(x), dy(y)) in evenset]
    assert len(pairs) == 8
    print(
        "Cubic field",
        f,
        "local image sizes",
        len(oddset),
        len(evenset),
        "global candidates 512 -> 64 -> 16 -> 8",
    )


def inverse(x, p, m):
    """Inverse modulo p^m, for m=1 or 2 at an inert prime."""
    assert m in [1, 2]
    u = next(a for a in q.residues(p) if (a * x) % p == q.one)
    return (u * (2 - u * x)) % (p**m)


def add(P, Q, a, b, p, m):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    mod = p**m
    if x == u and (y + v) % mod == q.zero:
        return None
    if x == u:
        assert y == v
        slope = (3 * x * x + 2 * a * x + b) * inverse(2 * y, p, m)
    else:
        slope = (v - y) * inverse(u - x, p, m)
    z = (slope * slope - a - x - u) % mod
    return z, (slope * (x - z) - y) % mod


def residues(L):
    p, m = {14: (3, 8), 18: (5, 27), 20: (3, 3), 24: (5, 14), 30: (7, 30)}[L]
    h = q.field({14: 7, 18: 9, 20: 5, 24: 2, 30: 5}[L])
    s = 2 * h - 1
    if L in [14, 18]:
        a = 4 - h * h
        b, c = a * (1 + h * h), a * h
        v = h * (h * h - 2)
        want = 2 * h * h + h if L == 14 else 4 + 10 * h + 10 * h * h
    elif L == 20:
        b, c = q.A(4), h
        v, want = -h, s
    elif L == 24:
        b, c = 4 + h, 1 + h
        v, want = 1 - h, 4 + 3 * h
    elif L == 30:
        b, c = 3 + h, h
        v, want = 2 - h, 6 + s
    r, t = b + 2 * c, b - 2 * c
    X = 8 - b + 2 * v
    G = (X, 4 * X)
    assert v * v == 16 - 4 * b + c * c
    a, B = 2 * b, r * t
    val = q.parameter(a, B, G, p, m)
    mod = p * p if L == 18 else p
    assert val % mod == want % mod
    assert any(((val * v) % p)[1:]) and any(val[1:])
    if L in [20, 24]:
        assert any(((val * c) % p)[1:])
    print("L", L, "X", X, "normalized parameter", val, "mod", p * p)
    # Directly compute the polynomial with the sign of the input changed.
    for x in range(p):
        u = x * x
        y = {
            14: u**3 - 7 * u**2 + 14 * u - 7,
            18: u**3 - 6 * u**2 + 9 * u - 3,
            20: (u - 2) ** 4 - 5 * (u - 2) ** 2 + 5,
            24: (u - 2) ** 4 - 4 * (u - 2) ** 2 + 1,
            30: u**4 - 7 * u**3 + 14 * u**2 - 8 * u + 1,
        }[L]
        if pow(y, p // 2, p) in [0, 1] and L != 30:
            assert u % p == 4 % p or (x == 0 and L in [20, 24]) or (L == 18 and u % p == 1)
    if L == 18:
        x, y = G
        for i in range(2, 13):
            x, y = add((x, y), G, a, B, p, 2)
        assert (y * inverse(2 * x, p, 2)) % 25 == 4 + 5 * h
        assert ((x - B * inverse(x, p, 1)) * 4) % 5 == 4 * h * h + h + 4
        print("12G coordinate and derivative checked mod 25 and mod 5.")
    if L == 30:
        G = (X % p, (4 * X) % p)
        R = [None]
        for _ in range(30):
            R.append(add(R[-1], G, a, B, p, 1))
        assert len(set(R)) == 30 and R[-1] is None and R[15] == (q.zero, q.zero)
        squares = [(x * x) % p for x in q.residues(p)]
        assert (
            1 + sum(squares.count((x * (x + r) * (x + t)) % p) for x in q.residues(p)) == 60
        )
        ok = []
        for j, P in enumerate(R):
            if P is not None and P[0] != q.zero:
                z = (P[1] * inverse(2 * P[0], p, 1)) % p
                if z[1] == 0:
                    ok.append((j, z[0]))
        assert ok == [(1, 2), (14, 2), (16, 5), (29, 5)]
        print("F49 multiples with finite rational residue", ok)


if __name__ == "__main__":
    for f in [7, 9]:
        verify_cubic(f)
    for L in [14, 18, 20, 24, 30]:
        residues(L)
    print("Finite checks passed.")
