"""Independent cyclic algebra check of the shallow quartet contradictions.
Ian Doxsee used Astra 6.3 extensively. Run with Python 3.10+.
"""

from math import gcd
from functools import cache
from pathlib import Path
from sympy import divisors


def verify(data):
    n, extra, size, a, b, c, f = data
    m = n // 2
    labels = a, b, c, f
    mask = (1 << n) - 1
    low = (1 << m) - 1

    def fold(x):
        return min(x % n, -x % n)

    X = [j for j in range(1, m + 1) if gcd(j, n) == 1]
    one = sum(1 << i for i in range(n) if gcd(i, n) == 1)

    def shift(x, j):
        j %= n
        return ((x << j) & mask) ^ (x >> (n - j))

    def mul(x, y):
        z = 0
        while x:
            w = x & -x
            z ^= shift(y, w.bit_length() - 1)
            x ^= w
        return z

    def sq(x):
        return mul(x, x)

    @cache
    def geom(i):
        t = n // gcd(n, i)
        v = sum(1 << (i * j % n) for j in range(2, t, 2))
        return one ^ mul(one, v)

    def eta(i):
        return shift(one, i) ^ shift(one, -i)

    def digit(i, j):
        d = shift(mul(geom(i + j), geom(i - j)), i)
        assert mul(d, eta(i) ^ eta(j)) == one
        return mul(eta(j), d)

    def bits(fun):
        return sum(1 << i for i, t in enumerate(X) if fun(t))

    allbits = (1 << len(X)) - 1
    units = [(allbits, one)]
    for t in divisors(n)[1:]:
        y = n // t
        for v in range(3, t, 2):
            if gcd(t, v) != 1:
                continue

            def pair(h):
                u = bits(lambda x: (v * fold(x * y * h) // n) % 2)
                return u, geom(y * h) ^ geom(y * h * v)

            p, l = pair(1)
            if n not in (35, 221):
                units.append((p, l))
            else:
                for h in X:
                    if n == 221 and h % 13 not in (1, 12):
                        continue
                    q, r = pair(h)
                    units.append((p ^ q, l ^ r))

    def square_dual(v):
        return sum(1 << (j - 1) for j in range(1, m + 1) if (v >> (2 * j % n)) & 1)

    for z in (-1, 1, 0):

        def A(j):
            if not z:
                return eta(j)
            w = geom(j) ^ geom(3 * j)
            assert mul(w, one ^ eta(j)) == one
            return w

        u, v, w, h = map(A, labels)
        S = u ^ v ^ w ^ h
        # S acts as a unit on the primitive component.
        r, q = S ^ one ^ 1, (1 << n) ^ 1
        while r:
            if r.bit_length() < q.bit_length():
                r, q = q, r
            r ^= q << (r.bit_length() - q.bit_length())
        assert q == 1
        R = mul(u ^ v, w ^ h)
        T = mul(u ^ w, v ^ h)
        twist = S if z == -1 else S ^ sq(S) if z == 1 else 0
        dr = twist ^ digit(a, b) ^ digit(f, c)
        dt = twist ^ digit(a, c) ^ digit(f, b)
        ds = twist ^ digit(a, f) ^ digit(b, c)

        def smallest(x):
            A, B, C, F = [-fold(x * y) for y in labels]
            sign = 1
            if z:
                for y in labels:
                    if 3 * fold(x * y) > n if z == -1 else 6 * fold(x * y) < n:
                        sign = -sign
            r = sign * (A - B) * (F - C)
            t = sign * (A - C) * (F - B)
            return (0, r, t).index(min(0, r, t))

        pos = [smallest(x) for x in X]
        sx = sum((i != 0) << j for j, i in enumerate(pos))
        sy = sum((i != 1) << j for j, i in enumerate(pos))
        # Unknowns in each row, from low bits to high:
        # constant, remaining sign per embedding, b, i, j, w.
        B = 1 + len(X)
        I = B + m
        J = I + m
        W = J + m
        piv = {}

        def add(t):
            while t and t.bit_length() in piv:
                t ^= piv[t.bit_length()]
            if t:
                piv[t.bit_length()] = t

        def times(y, k):
            return ((shift(y, -k) ^ shift(y, k)) >> 1) & low

        s2 = sq(S)
        for k in range(1, m + 1):
            t = 1 << (k - 1)
            s = 1 << (fold(k * ((n + 1) // 2)) - 1)
            add(((s ^ t) << B) ^ ((S >> k) & 1))
            add((times(s2, k) << W) ^ (s << B))
            add((times(R, k) << W) ^ ((s ^ t) << I))
            add((times(T, k) << W) ^ ((s ^ t) << J))
        for neg, d in units:
            if 1 in piv:
                break
            l1 = (square_dual(mul(d, dr)) << I) ^ (square_dual(mul(d, dt)) << J)
            l2 = (square_dual(mul(d, dr ^ ds)) << I) ^ (
                square_dual(mul(d, ds ^ one)) << J
            )
            add((((mul(d, R ^ T) >> 1) & low) << W) ^ l1 ^ ((neg & sx) << 1))
            add((((mul(d, T) >> 1) & low) << W) ^ l2 ^ ((neg & sy) << 1))
        assert 1 in piv, (n, z)
    return n


if __name__ == "__main__":
    from multiprocessing import Pool

    rows = [
        tuple(map(int, s.split()))
        for s in Path("orbit_quartets.txt").read_text().splitlines()
    ]
    with Pool(3) as pool:
        for n in pool.imap_unordered(verify, rows):
            print(n, flush=True)
