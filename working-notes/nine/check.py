"""Small finite calculations in nine.md. Python >=3.10, no dependencies.
Use assertions (run without -O). No point search or rank routines.
"""

from fractions import Fraction as F
from itertools import product

from collections import Counter

assert __debug__


# Arithmetic in a monic polynomial basis. Set a new relation only between tests.
def field(name):
    global rel, degree, gen, one, zero, minus
    rel = {7: (1, 2, -1), 9: (-1, 3, 0), 5: (1, 1), 2: (2, 0)}[name]
    degree = len(rel)
    gen, one, zero, minus = A(0, 1), A(1), A(0), A(-1)
    return gen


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


def descents():
    for f, a, b, c, counts in [
        (9, 9, 6, 1, [3, 24]),
        (7, 49, 686, 2401, [3, 21]),
        (9, 27, 162, 243, [3, 16]),
    ]:
        h = field(f)
        theta, e = {
            9: (-((1 - h) ** 2), -h),
            49: (7 * h - 14, h * h - 2),
            27: (-3 * (h * h - h + 1), -h),
        }[a]
        assert theta**3 + a * theta**2 + b * theta + c == zero
        squares = {(e * t * t) % 4 for t in residues(2)}
        assert all(
            (u - v * theta) % 4 not in squares for u in range(4) for v in (0, 1) if u % 2 or v
        )
        assert counts == [card(a, b, c, p) for p in (5, 19)]
    print("Three cubic descents: no matches mod 4. Reduction orders verified.")


def card(a, b, c, p):
    return 1 + sum(
        (y * y - x**3 - a * x * x - b * x - c) % p == 0
        for x, y in product(range(p), repeat=2)
    )


def unit_set():
    return {(x * x) % 8 for x in residues(4) if x % 2 != zero}


def dyadic(x):
    assert x != zero
    v = 0
    while x % 2 == zero:
        x = A(*(t // 2 for t in x))
        v += 1
    return v, x % 8


def cubic_table():
    for f in [7, 9]:
        h = field(f)
        k, a = h * h - 2, 4 - h * h
        r, t = a * (1 + h) ** 2, a * (1 - h) ** 2
        sq = unit_set()

        def signature(x):
            v, u = dyadic(x)
            assert v < 2
            return v, min((u * s) % 8 for s in sq)

        possible = set()
        for w in residues(8):
            for b, c in [(w * w - r, w * w - t), (1 - 4 * r * w * w, 1 - 4 * t * w * w)]:
                if signature(b) == signature(c):
                    possible.add(signature(b))
        candidates = {
            s * h**i * k**j * a**m
            for s in [1, -1, 2, -2]
            for i, j, m in product(range(2), repeat=3)
        }
        found = {x for x in candidates if signature(x) in possible}
        expected = {one, -a, h * k, -a * h * k} if f == 7 else {one, -a, -k, a * k}
        assert len(candidates) == 32 and found == expected
        print("Dyadic candidates for", f * 2, sorted(found))


def fifteen():
    h = field(5)
    r, t = 3 * (2 + h), 2 - h
    sq = unit_set()
    for a in residues(8):
        for b, c in [
            (3 * a * a - r, 3 * a * a - t),
            (1 - 12 * r * a * a, 1 - 12 * t * a * a),
        ]:
            assert dyadic(b)[0] <= 1 and dyadic(c)[0] <= 1
            v, w = dyadic(3 * b * c)
            assert v % 2 or w not in sq
    for p, n in [(7, 48), (13, 160)]:
        squares = Counter((x * x) % p for x in residues(p))
        assert 1 + sum(squares[(x * (x - r) * (x - t)) % p] for x in residues(p)) == n
    print("Index 15: 128 failed dyadic tests. Reduction orders 48, 160.")


# Raw Jacobian coordinates. Keep fractions integral modulo p^3.
# Model Y^2 = X^3 + a X^2 + b X. Addition always uses the affine base point.
def parameter(a, b, G, p, m):
    q = p**3
    x, y = G
    assert y * y == x * (x * x + a * x + b)
    assert (b * (a * a - 4 * b)) % p != zero
    X, Y, Z = x % q, y % q, one
    for bit in bin(m)[3:]:
        # double by clearing the tangent denominator
        u = (3 * X * X + 2 * a * X * Z**2 + b * Z**4) % q
        v = (2 * Y) % q
        Z = (v * Z) % q
        X1 = (u * u - a * Z**2 - 2 * X * v * v) % q
        Y1 = (u * (X * v * v - X1) - Y * v**3) % q
        X, Y = X1, Y1
        if bit == "1":
            # intercept of chord with G
            v = (x * Z**2 - X) % q
            u = (y * Z**3 - Y) % q
            Z = (v * Z) % q
            X1 = (u * u - (a + x) * Z**2 - X * v * v) % q
            Y1 = (u * (X * v * v - X1) - Y * v**3) % q
            X, Y = X1, Y1
        assert (Y**2 - X * (X**2 + a * X * Z**2 + b * Z**4)) % q == zero
    assert Z % p == zero and Y % p != zero and X % p != zero
    inv = next(w for w in residues(p) if (Y * w) % p == one)
    inv = (inv * (2 - Y * inv)) % (p * p)
    assert (inv * Y) % (p * p) == one
    return (-X * A(*(n // p for n in Z)) * inv) % (p * p)


def poly(n, x):
    u = x * x
    return {
        7: u**3 + 5 * u**2 + 6 * u + 1,
        9: u**3 + 6 * u**2 + 9 * u + 1,
        14: u**3 + 7 * u**2 + 14 * u + 7,
        18: u**3 + 6 * u**2 + 9 * u + 3,
        15: u**4 + 9 * u**3 + 26 * u**2 + 24 * u + 1,
        20: (u + 2) ** 4 - 5 * (u + 2) ** 2 + 5,
        24: (u + 2) ** 4 - 4 * (u + 2) ** 2 + 1,
        30: u**4 + 7 * u**3 + 14 * u**2 + 8 * u + 1,
    }[n]


def disks():
    for n in [7, 14, 18, 20, 24, 30]:
        p, m = {7: (3, 8), 14: (3, 3), 18: (7, 30), 20: (3, 3), 24: (5, 7), 30: (7, 10)}[n]
        h = field({7: 7, 14: 7, 18: 9, 20: 5, 24: 2, 30: 5}[n])
        s = 2 * h - 1  # sqrt(5) when using phi
        lifts = []
        if n == 7:
            k = h * h - 2
            b, c = h * h + k * k, h * k
            x = 6 * h * h - 5 * h - 3
            G = (x, 4 * x)
            lifts = [(2, 3 * h * h - 2 * h - 7)]
            wanted = 2 * h * h + h + 2
        if n in (14, 18):
            b, c = (4 - h * h) * (1 + h * h), (4 - h * h) * h
            if n == 14:
                G = (16 - 4 * h - 7 * h * h, 20 * h * h + 11 * h - 45)
                wanted = 2 * h * h + h + 2
            else:
                x = 3 * h * h + 3 * h
                G = (x, x)
                wanted = 2 * h * h + 5 * h + 2
                lifts = [(F(1, 2), F(3, 2) * h * h + h - F(9, 4))]
        if n == 20:
            b, c = A(4), h
            G = (2 - h, one)
            wanted = 5 + 3 * s
        if n == 24:
            b, c = 4 + h, 1 + h
            G = (A(F(1, 2)), 1 - F(1, 4) * h)
            wanted = 12 + 20 * h
        if n == 30:
            b, c = 3 + h, h
            x = 7 + 11 * h
            G = (x, 4 * x)
            lifts = [(2, 5 * h - 2)]
            wanted = 13 + 35 * s
        if n != 18:
            lifts.append((0, c))
        v0 = parameter(-2 * b, b * b - 4 * c * c, G, p, m)
        assert v0 % (p if n < 20 else p * p) == wanted % (p if n < 20 else p * p)
        assert any(v0[1:]) and v0 % p != zero
        ok = {i for i in range(p) if poly(n, i) % p in {j * j % p for j in range(p)}}
        if n == 24:
            assert ok == {0, 1, p - 1}
            ok = {0}
        for z, v in lifts:
            assert v * v == z**4 + b * z**2 + c * c
            assert any(((v0 * v) % p)[1:])
            for sign in [1, -1]:
                ok.discard(sign * z.numerator * pow(z.denominator, -1, p) % p)
        assert not ok
        print("Index", n, "normalized parameter mod", p * p, tuple(v0), "in integral basis")


def two_power():
    h = field(2)
    e = 2 + h
    for sign, G, m, want in [
        (1, (-((1 + h) ** 2), (1 + h) ** 2), 7, 2 + h),
        (-1, (4 * e, 2 * e * e), 14, h),
    ]:
        v0 = parameter(4 * sign * e, e**3, G, 3, m)
        assert v0 % 3 == want and (v0 * e) % 3 != zero and ((v0 * e) % 3)[1]
        print("Power of two, sign", sign, "normalized parameter mod 3", tuple(v0 % 3))
    assert card(-4, 2, 0, 3) == 2
    assert [card(-8, 8, 0, p) for p in [3, 5, 7]] == [6, 6, 8]
    for p in [3, 5]:
        assert len(orbit((8 % p, 8 % p), p, -8, 8)) == 6
    assert [
        z
        for z in range(5)
        if 2 * ((z * z + 2) ** 4 - 4 * (z * z + 2) ** 2 + 2) % 5 in [0, 1, 4]
    ] == [0, 1, 4]


def add(P, Q, p, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and (y + v) % p == 0:
        return None
    k = (
        (v - y) * pow(u - x, -1, p)
        if u != x
        else (3 * x * x + 2 * a * x + b) * pow(2 * y, -1, p)
    ) % p
    z = (k * k - a - x - u) % p
    return z, (k * (x - z) - y) % p


def orbit(G, p, a, b):
    R = [None]
    P = G
    while P is not None:
        R.append(P)
        P = add(P, G, p, a, b)
    return R


def sieve():
    assert [card(8, 12, 0, p) for p in [5, 7]] == [8, 12]
    keep = [list(range(8)) for _ in range(4)]
    for p in [5, 11, 19]:
        R = orbit((2, 8 % p), p, 8, 12)
        assert len(R) == (4 if p == 5 else 8)
        T = [None, (0, 0), (-2 % p, 0), (-6 % p, 0)]
        rows = [[add(Q, S, p, 8, 12) for Q in R] for S in T]
        assert len(set(sum(rows, []))) == card(8, 12, 0, p)

        def allowed(Q):
            if Q is None or Q[0] == 0:
                return p != 5
            x, y = Q
            z2 = (y * pow(2 * x, -1, p) - 2) % p
            return z2 == 1 if p == 5 else z2 in {x * x % p for x in range(p)}

        keep = [
            [j for j in row if allowed(points[j % len(R)])] for row, points in zip(keep, rows)
        ]
        print("Index 24 through", p, keep)
    assert not any(keep)


def atoms():
    # Recurrence and exact divisibility. More samples than either polynomial degree.
    for P in range(1, 22):
        U = [0, 1]
        atom = {}
        for n in range(2, 31):
            U.append(P * U[-1] + U[-2])
            a = U[n]
            for d in atom:
                if n % d == 0:
                    a, rem = divmod(a, atom[d])
                    assert rem == 0
            atom[n] = a
            if n in [7, 9, 14, 15, 18, 20, 24, 30]:
                assert a == poly(n, P)
    assert poly(7, 2) == 169 and poly(30, 2) == 961 and 64 * poly(18, F(1, 2)) == 361
    print("Cyclotomic factors and three exceptional values verified.")


if __name__ == "__main__":
    atoms()
    descents()
    cubic_table()
    fifteen()
    disks()
    two_power()
    sieve()
    print("Finite checks passed.")
