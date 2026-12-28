"""The quartic-field disk tests. Standard Python >= 3.10 with assertions.
Vectors list coefficients in ascending order in the indicated power basis.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

assert __debug__
degree = 4


class A(tuple):
    def __new__(cls, *v):
        return tuple.__new__(cls, v + (0,) * (degree - len(v)))

    def __neg__(x):
        return A(*(-u for u in x))

    def __add__(x, y):
        if not isinstance(y, A):
            y = A(y)
        return A(*(a + b for a, b in zip(x, y)))

    __radd__ = __add__

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if not isinstance(y, A):
            return A(*(v * y for v in x))
        c = [0] * (2 * degree - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i + j] += a * b
        while len(c) > degree:
            b = c.pop()
            for i, a in enumerate(rel):
                c[len(c) - degree + i] += b * a
        return A(*c)

    __rmul__ = __mul__

    def __pow__(x, n):
        assert n >= 0
        v = one
        for _ in range(n):
            v *= x
        return v

    def __mod__(x, m):
        return A(*(v.numerator * pow(v.denominator, -1, m) % m for v in x))


def residues(n):
    return (A(*x) for x in product(range(n), repeat=degree))


def setup(n, t):
    """Construct the elliptic curve y^2=x(x^2+P x+Q). Here P,Q are curve coefficients."""
    global a, b, c, d, T, one, P, Q, zero, known, extra, rel

    rel = {
        15: (-1, 9, -26, 24),
        16: (-2, 0, 4, 0),
        20: (-1, 8, -19, 12),
        24: (-1, 8, -20, 16),
        30: (-1, 7, -14, 8),
    }[n]
    one = A(1)
    zero = A(0)
    c = A(0, 1)
    if n in [15, 16]:
        T = one
        extra = []
        if n == 15:
            a, b, d = (
                A(337, -1742, 2089, -88),
                A(20, -148, 281, -12),
                A(-333, 1889, -2370, 100),
            )
            if t:
                T = A(64, -321, 380, -16)
            known = (
                {F(-1, 4): A(1036, -5389, 6480, -273) * F(1, 8)}
                if t
                else {F(0): A(55, -295, 356, -15)}
            )
        else:
            c, a, b, d = [
                v * F(1, 2)
                for v in [A(0, 0, 2, 1), A(0, 0, 2, -1), A(8, -10, -2, 3), A(8, 10, -2, -3)]
            ]
            known = {F(-1, 4): A(-1, 2, 1, -1) * F(1, 8)}
            extra.append((A(0, -7, 0, 2), A(-12, 6, 4, -2)))
        P = T * (b + d - 2 * a)
        Q = T * T * (a - b) * (a - d)
        extra += [(T * (x + a), y) for x, y in known.items()]
        for x, y in extra:
            assert y * y == x * (x * x + P * x + Q), (n, t, x, y)
        return
    a, b, d = {
        20: (A(64, -257, 188, -16), A(8, -35, 34, -3), A(-60, 291, -222, 19)),
        24: (A(64, -257, 252, -16), A(14, -88, 138, -9), A(-62, 344, -390, 25)),
        30: (A(-1, 6, -1), A(16, -48, 31, -4), A(-7, 41, -30, 4)),
    }[n]
    assert all(r**4 == sum(v * r**i for i, v in enumerate(rel)) for r in [a, b, d, c])
    T = [one, c][t]
    P = T * (b + d - 2 * a)
    Q = T * T * (a - b) * (a - d)
    base = {20: A(56, -238, 176, -15), 24: A(28, -104, 95, -6), 30: A(97, -354, 232, -30)}[
        n
    ] * F(1, 8)
    known = {F(-1 if n != 30 else 1, 4): base} if t == 0 else {F(0): -c}
    extra = []
    if n == 30:
        if t == 0:
            extra.append((A(-7, 27, -16, 2), A(5, -28, 22, -3)))
        else:
            known[F(-1, 4)] = A(4, -13, 8, -1) * F(1, 8)
    extra += [(T * (x + a), y) for x, y in known.items()]
    for x, y in extra:
        assert y * y == x * (x * x + P * x + Q), (n, t, x, y)


def inv(x):
    """Invert in the residue ring by exponentiation, then lift once to p^2."""
    y = one
    u = x % p
    j = p**degree - 2
    while j:
        if j % 2:
            y = (u * y) % p
        u = (u * u) % p
        j //= 2
    assert (y * x) % p == one, (x, "not unit")
    return (y * (2 - x * y)) % m


def logP(x, y):
    """Use division polynomials to compute the leading digit of -X(MG)/Y(MG)."""
    x, y = x % m, y % m
    assert (y * y - x * (x * x + P * x + Q)) % m == zero
    i2y = inv(2 * y)

    @lru_cache(None)
    def f(i):
        if i == 0:
            return zero
        if i == 1:
            return one
        if i == 2:
            return 2 * y % m
        if i == 3:
            return (3 * x**4 + 4 * P * x**3 + 6 * Q * x * x - Q * Q) % m
        if i == 4:
            return (
                2
                * y
                * (
                    2 * x**6
                    + 4 * P * x**5
                    + 10 * Q * x**4
                    - 10 * Q**2 * x**2
                    - 4 * P * Q**2 * x
                    - 2 * Q**3
                )
            ) % m
        k = i // 2
        if i % 2:
            return (f(k + 2) * f(k) ** 3 - f(k - 1) * f(k + 1) ** 3) % m
        return (i2y * f(k) * (f(k + 2) * f(k - 1) ** 2 - f(k - 2) * f(k + 1) ** 2)) % m

    assert f(M) % p == zero
    zz = A(*(w // p for w in f(M)))
    xx = x * f(M) ** 2 - f(M - 1) * f(M + 1)
    yy = (f(M + 2) * f(M - 1) ** 2 - f(M - 2) * f(M + 1) ** 2) * i2y * pow(2, -1, m)
    return (-zz * xx * inv(yy)) % p


def lucas_factor(n, x):
    """At P=1 and C=x, computed directly by recurrence."""
    u, v = 0, 1
    atoms = {}
    for j in range(2, n + 1):
        u, v = v, v + x * u
        part = v
        for i, f in atoms.items():
            if j % i == 0:
                part, rem = divmod(part, f)
                assert not rem
        atoms[j] = part
    return atoms[n]


def check_row(n, t, prime, mult):
    global p, m, M
    p, m, M = prime, prime**2, mult
    assert gcd(p, M) == 1
    global degree
    degree = 4
    setup(n, t)
    roots = (a, b, c, d)
    assert len(set(roots)) == 4
    if n == 15 and t:
        assert T * (4 * c - 1) == c
    # Degree <= 15 in x on the left and <= 4 on the right.
    for x in range(1, 18):
        assert (2 if n == 16 else 1) * (a + x) * (b + x) * (c + x) * (d + x) == A(
            lucas_factor(n, x)
        )
    rank = 2 if n in (16, 30) else 1
    check_disks(n, t, roots, rank)


def check_disks(n, t, roots, rank, twists=None, sqrt=None):
    """Test rational poles, integral residues, all ordinates and the next digit."""
    inv(T)
    inv(Q * (P**2 - 4 * Q))
    logs = [logP(*G) for G in extra]
    span = {sum(j * v for j, v in zip(co, logs)) % p for co in product(range(p), repeat=rank)}
    assert len(logs) == rank and len(span) == p**rank
    # No direction of an infinite disk can occur.
    assert all(any(((T * v * v) % p)[1:]) for v in span if v != zero)
    sq = {}
    if twists is None:
        twists = [T] * len(roots)
    assert len(twists) == len(roots)
    for z in residues(p) if sqrt is None else []:
        sq.setdefault(z * z % p, []).append(z)
    assert zero not in [T * (u + e) % p for e in roots for u in range(p)]

    def solutions(z):
        if z not in sq:
            sq[z] = sqrt(z) if sqrt else []
        return sq[z]

    expect = {
        (xx.numerator * pow(xx.denominator, -1, m) % m, (sign * yy) % p)
        for xx, yy in known.items()
        for sign in [-1, 1]
    }
    survived = set()
    disks = 0
    for u in range(p):
        if not all(solutions(t * (u + e) % p) for t, e in zip(twists, roots)):
            continue
        x = T * (u + a) % m
        y2 = x * (x * x + P * x + Q)
        assert solutions(y2 % p)
        for w in solutions(y2 % p):
            disks += 1
            y = (w + (y2 - w * w) * inv(2 * w)) % m
            v = logP(x, y)
            direction = (M * T * inv(2 * y)) % p
            for j in range(p):
                if (v + j * direction) % p in span:
                    survived.add((u + p * j, w))
                    assert direction not in span
            # Cross-check the differential formula at a displaced point.
            x1 = (x + p * T) % m
            rhs = x1 * (x1 * x1 + P * x1 + Q)
            y1 = (y + (rhs - y * y) * inv(2 * y)) % m
            assert logP(x1, y1) == (v + direction) % p
    assert survived == expect
    print(
        n,
        t,
        "p",
        p,
        "M",
        M,
        "logs",
        logs,
        "disks",
        disks,
        "survivors",
        len(survived),
        "x",
        list(map(str, known)),
    )


if __name__ == "__main__":
    for row in [
        (15, 0, 7, 2480),
        (15, 1, 7, 2480),
        (16, 0, 5, 644),
        (20, 0, 7, 2420),
        (20, 1, 7, 2420),
        (24, 0, 5, 24),
        (24, 1, 13, 1584),
        (30, 0, 7, 2448),
        (30, 1, 19, 2688),
    ]:
        check_row(*row)
    print("All nine disk computations passed.")
