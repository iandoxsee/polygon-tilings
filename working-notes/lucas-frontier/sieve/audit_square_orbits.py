"""A square orbit and three shallow quartets.
Run after audit_sign_recovery.py. Ian Doxsee used Astra 6.3 extensively.
"""

from pathlib import Path
from math import gcd
from itertools import combinations
from functools import cache
from sympy import Poly, cyclotomic_poly
from audit_composite_half import fold, red, row
from audit_paired_support import fourth
from sympy import divisors, factorint, isprime, primitive_root


def units(n):
    return [i for i in range(1, n // 2 + 1) if gcd(i, n) == 1]


def orbit(n, extra=0):
    X = units(n)
    d = len(X)
    idx = {x: i for i, x in enumerate(X)}
    p = min(factorint(n))
    q = max(factorint(n))
    cf = (
        n in (595, 665)
        or n == p * q
        and (p % 4 == 3 or q % 4 == 3 or pow(p, (q - 1) // 2, q) == q - 1)
    )
    U = {}
    for f in divisors(n)[1:]:
        y = [fold(x, f) for x in X]
        for v in range(3, f, 2):
            if gcd(v, f) == 1:
                row(U, sum((v * x // f % 2) << i for i, x in enumerate(y)))
    if cf:
        odd = d // (d & -d)
        rows = {}
        for i, x in enumerate(X):
            j = fold(pow(x, odd, n), n)
            rows[j] = rows.get(j, 0) ^ (1 << i)
        for b in rows.values():
            row(U, b)
    finite = {}
    for l in [4 * n * i + 1 for i in range(1, 50) if isprime(4 * n * i + 1)][:extra]:
        z = pow(int(primitive_root(l)), (l - 1) // n, l)
        bits = [0] + [
            int(pow(1 - pow(z, i, l), (l - 1) // 2, l) != 1) for i in range(1, n)
        ]
        for f in divisors(n)[1:]:
            y = [x * (n // f) % n for x in X]
            for v in range(3, f, 2):
                if gcd(v, f) == 1:
                    row(
                        finite if n == 221 else U,
                        sum((bits[x] ^ bits[v * x % n]) << i for i, x in enumerate(y)),
                    )
    if n == 221:
        U = finite
    if not cf:
        gens = []
        H = {1}
        for x in X:
            if x in H:
                continue
            gens.append(x)
            P = {1}
            z = x
            while z != 1:
                P.add(z)
                z = fold(z * x, n)
            H = {fold(a * b, n) for a in H for b in P}

        def diff(x, v):
            w = 0
            while v:
                a = v & -v
                v ^= a
                w ^= 1 << idx[fold(x * X[a.bit_length() - 1], n)]
            return w

        V = {}
        for g in gens + [fold(x * y, n) for x, y in combinations(gens, 2)]:
            for a, _ in U.values():
                b = a ^ diff(g, a)
                c = a ^ diff(g * g, a) if n == 221 else b ^ diff(g * g, b)
                for h in gens:
                    row(V, c ^ diff(h, c))
        U = V
    return [x for i, x in enumerate(X) if not red(U, 1 ^ (1 << i))[0]]


def verify(n, labels):
    U = units(n)
    d = len(U)
    md = int("".join(str(int(c) % 2) for c in Poly(cyclotomic_poly(n)).all_coeffs()), 2)

    def norm(x):
        while x.bit_length() > 2 * d:
            x ^= md << (x.bit_length() - 1 - 2 * d)
        return x

    @cache
    def inv(x):
        a, b, c, e = x, md, 1, 0
        while b:
            z = a.bit_length() - b.bit_length()
            if z < 0:
                a, b, c, e, z = b, a, e, c, -z
            a ^= b << z
            c ^= e << z
        if a != 1:
            raise ValueError
        return norm(c)

    def mul(x, y):
        z = 0
        while x:
            a = x & -x
            x ^= a
            z ^= y << (a.bit_length() - 1)
        return norm(z)

    def sq(x):
        return mul(x, x)

    def Z(j):
        return norm(1 << (j % n))

    def E(j):
        return Z(j) ^ Z(-j)

    M = {}
    for i, j in enumerate(U):
        row(M, E(j), 1 << i)
    assert len(M) == d

    def vector(x):
        u, v = red(M, x)
        assert not u
        return v

    def trace(x):
        return vector(x).bit_count() % 2

    AS = {}
    K = []
    for j in U:
        x = E(j)
        u, v = red(AS, sq(x) ^ x, x)
        if u:
            AS[u.bit_length()] = u, v
        else:
            K.append(v)

    def solve(x):
        u, v = red(AS, x)
        return v, u

    def bits(f):
        return sum(1 << i for i, j in enumerate(U) if f(j))

    A = (1 << d) - 1
    # independent sign rows and corresponding digits
    mat = {}
    row(mat, A, 1)
    for t in divisors(n)[1:]:
        for v in range(3, t, 2):
            if gcd(v, t) > 1:
                continue
            T = n // t
            s = bits(lambda j: v * fold(j, t) // t % 2)
            digit = inv(1 ^ Z(T)) ^ inv(1 ^ Z(v * T))
            if n not in (35, 221):
                row(mat, s, digit)
            else:
                for h in (range(14, 221, 13) if n == 221 else U):
                    if gcd(h, n) != 1:
                        continue
                    ss = bits(lambda j: v * fold(j * h, t) // t % 2)
                    dd = inv(1 ^ Z(T * h)) ^ inv(1 ^ Z(v * T * h))
                    row(mat, s ^ ss, digit ^ dd)
    # Extend the real trace linearly on the polynomial basis,
    # then transpose multiplication by each unit digit.
    tm = 0
    for j, (v, u) in sorted(M.items()):
        tm |= (((v & tm).bit_count() ^ u.bit_count()) % 2) << (j - 1)
    for i in range(2 * d, 4 * d):
        tm |= (((tm & (md << (i - 2 * d))).bit_count()) % 2) << i

    def dual(u):
        r = 0
        while u:
            b = u & -u
            u ^= b
            r ^= tm >> (b.bit_length() - 1)
        return r & ((1 << (2 * d)) - 1)

    mat = {k: (m, dual(u)) for k, (m, u) in mat.items()}

    def signs(x, s=0):
        for k, (m, u) in sorted(mat.items()):
            s |= (((x & u).bit_count() % 2) ^ ((s & m).bit_count() % 2)) << (k - 1)
        return s

    free = [signs(0, 1 << i) for i in range(d) if i + 1 not in mat]

    def check(labels, z):
        a, b_, k, f = labels
        D = [E(i) for i in labels]
        V = [(e if z == 0 else inv((z % 2) ^ e)) for e in D]
        va, vb, vk, vf = V
        R = mul(va ^ vb, vf ^ vk)
        T = mul(va ^ vk, vf ^ vb)

        def neg(i, j):
            return bits(lambda y: fold(i * y, n) > fold(j * y, n))

        tw = 0
        if abs(z) == 1:
            for i in labels:
                tw ^= bits(
                    lambda y: (
                        3 * fold(i * y, n) > n if z == -1 else 6 * fold(i * y, n) < n
                    )
                )
        nr = tw ^ neg(a, b_) ^ neg(f, k)
        nt = tw ^ neg(a, k) ^ neg(f, b_)
        ns = tw ^ neg(a, f) ^ neg(b_, k)
        least = [A & ~(nr | nt), nr & ns, nt & ~ns]
        assert sum(least) == A and least[0] ^ least[1] ^ least[2] == A
        S = va ^ vb ^ vk ^ vf
        try:
            si = inv(sq(S))
        except ValueError:
            return False
        b0, err = solve(S)
        if err:
            print("No ordinate", n, z)
            return True

        def L(i, j):
            return mul(E(j), inv(E(i) ^ E(j)))

        u = S if z == -1 else (S ^ sq(S)) if z == 1 else 0
        Dr = u ^ L(a, b_) ^ L(f, k)
        Dt = u ^ L(a, k) ^ L(f, b_)
        Ds = u ^ L(a, f) ^ L(b_, k)

        def test(s, t):
            return (s & least[0]) ^ (t & least[1]) ^ ((s ^ t) & least[2])

        def column(b, i, j):
            w = mul(sq(b), si)
            r = mul(R, w)
            t = mul(T, w)
            ii, h1 = solve(r)
            jj, h2 = solve(t)
            if b in K or b == 0:
                assert h1 == h2 == 0
            i ^= ii
            j ^= jj
            x = r ^ t ^ mul(sq(i), Dr) ^ mul(sq(j), Dt)
            y = t ^ mul(sq(i), Dr ^ 1) ^ mul(sq(i ^ j), Ds ^ 1)
            return test(signs(x), signs(y)) ^ (h1 << d) ^ (h2 << (3 * d))

        C = {}
        for x in free:
            row(C, test(x, 0))
            row(C, test(0, x))
        for e in K:
            row(C, column(e, 0, 0))
            row(C, column(0, e, 0))
            row(C, column(0, 0, e))
        return red(C, column(b0, 0, 0))[0] != 0

    for center in (-1, 1, 0):
        assert check(labels, center), (n, center)


def validate(data):
    n, extra, size, *labels = data
    J = orbit(n, extra)
    assert len(J) == size and len(set(labels)) == 4 and all(a in J for a in labels)
    for p in factorint(n):
        if n == 35 or (n == 221 and p == 17):
            continue
        assert len({fold(v, n // p) for v in labels}) in (1, 4)
    verify(n, labels)
    return n


if __name__ == "__main__":
    from multiprocessing import Pool

    if not __debug__:
        raise RuntimeError("Enable assertions")
    supports = {
        n
        for n in range(35, 1201, 2)
        if n % 3 and len(factorint(n)) >= 2 and max(factorint(n).values()) == 1
    }
    group = {n for n in supports if fourth(n, max(factorint(n)), divisors(n))}
    halving = {95, 115, 235, 413, 517, 655, 917} - group
    quartic = {65, 1105}
    expected = supports - group - halving - quartic
    data = [
        tuple(map(int, r.split()))
        for r in Path("orbit_quartets.txt").read_text().splitlines()
    ]
    assert len(data) == len(expected) and {r[0] for r in data} == expected
    print(
        "Fourth powers, halving, quartic, orbit:",
        len(group),
        len(halving),
        len(quartic),
        len(expected),
    )
    with Pool(3) as pool:
        assert set(pool.imap_unordered(validate, data)) == expected
    print("Verified all three centers on", len(expected), "supports.")
