"""Index 36. Finite checks in §§4–5, standard library only.
Center 0 denotes infinity, column numbers begin at 0.
The two rank calculations and the rank-zero twist use GP separately.
"""
from fractions import Fraction as F
from functools import lru_cache


def mod(x, m=25):
    return x.numerator * pow(x.denominator, -1, m) % m


def lg(x):
    z = mod(x)
    return (pow(z, 4, 25) - 1) // 5 * 4 % 5
curves = [(0, -3, -1), (9, 18, 9)]


def add(i, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a, b, c = curves[i]
    x, y = P
    X, Y = Q
    if x == X and y != Y:
        return None
    s = F(Y - y, X - x) if x != X else F(3 * x * x + 2 * a * x + b, 2 * y)
    r = s * s - a - x - X
    return (r, s * (x - r) - y)


def mul(i, P, k):
    Q = None
    for _ in range(k):
        Q = add(i, P, Q)
    return Q


# Return L(x,1)/5 modulo five via the ordinary division polynomials.
def lam(i, x, y):
    a, b, c = curves[i]
    d = 4 * a
    e = 2 * b
    f = 4 * c
    g = 4 * a * c - b * b

    @lru_cache(None)
    def psi(n):
        if n <= 2:
            return [0, 1, 2 * y][n]
        if n == 3:
            return 3 * x ** 4 + d * x ** 3 + 3 * e * x ** 2 + 3 * f * x + g
        if n == 4:
            return 2 * y * (2 * x ** 6 + d * x ** 5 + 5 * e * x ** 4 + 10 * f * x ** 3 + 10 * g * x * x + (d * g - e * f) * x + e * g - f * f)
        j = n // 2
        if n % 2:
            return psi(j + 2) * psi(j) ** 3 - psi(j - 1) * psi(j + 1) ** 3
        return F(psi(j), 2 * y) * (psi(j + 2) * psi(j - 1) ** 2 - psi(j - 2) * psi(j + 1) ** 2)
    k = [7, 9][i]
    phi = x * psi(k) ** 2 - psi(k - 1) * psi(k + 1)
    return -lg(phi) * pow(2 * k * k, -1, 5) % 5

# Logarithms and local heights, divided by five and reduced modulo five.
G = [(-1, 1), (-3, 3)]
L = []
C = []
for i in [0, 1]:
    k = [7, 9][i]
    x, y = mul(i, G[i], k)
    l = mod(-x / y / (5 * k), 5)
    L.append(l)
    h = lam(i, *G[i]) + [F(1, 4) * lg(2), F(1, 3) * lg(3)][i]
    C.append(mod(h, 5))
assert L == [2, 4] and C == [2, 3]
candidates = []

# Reduce equation (2) in each of the three representative discs.
for t in [1, 2, 0]:
    for typ, dc in enumerate([F(1, 4), 0, F(-1, 3)]):
        sols = []
        for j in range(5):
            if t:
                x = t + 5 * j
                y = 1 + 5 * j * (3 * t ** 5 - 12 * t ** 3 + 9 * t)
                w = lam(0, x * x - 2, y) - lam(1, F(-3, x * x), F(3 * y, x ** 3)) + lg(x)
                m = ([0, 1, -2][t] + j * t * pow(L[0], -1, 5)) % 5
                n = (t + j * pow(L[1], -1, 5)) % 5
            else:
                w = -lam(1, 0, 3)
                m = -j * pow(L[0], -1, 5) % 5
                n = 0
            w += dc * lg(2) - F(1, 3) * lg(3) - C[0] * m * m + C[1] * n * n
            if not mod(w, 5):
                sols.append((j, m, n))
        print('Center (0 means infinity), column, triples', t, typ, sols)
        candidates.extend(((t, typ, j, m, n) for j, m, n in sols))


# Finite elliptic group arithmetic and images of the two maps.
def addu(i, P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    a, b, c = curves[i]
    x, y = P
    u, v = Q
    if (x - u) % p == 0 and (y + v) % p == 0:
        return None
    s = ((v - y) * pow(u - x, -1, p) if (x - u) % p else (3 * x * x + 2 * a * x + b) * pow(2 * y, -1, p)) % p
    z = (s * s - a - x - u) % p
    return (z, (s * (x - z) - y) % p)


def orders(i, p):
    h = {None: 0}
    P = tuple((u % p for u in G[i]))
    while P is not None:
        h[P] = len(h)
        P = addu(i, P, G[i], p)
    return h


def leg(x, p):
    return (pow(x, (p - 1) // 2, p) + 1) % p - 1


def count(i, p):
    a, b, c = curves[i]
    return p + 1 + sum((leg(x ** 3 + a * x * x + b * x + c, p) for x in range(p)))


def allowed(p):
    h = [orders(i, p) for i in (0, 1)]
    out = set()
    for t in list(range(p)) + [None]:
        for y in range(p):
            if t is None:
                if y * y % p != 1:
                    continue
                P = None
                Q = (0, 3 * y % p)
            else:
                if (t ** 6 - 6 * t ** 4 + 9 * t * t - 3 - y * y) % p:
                    continue
                P = ((t * t - 2) % p, y)
                Q = (-3 * pow(t, -2, p) % p, 3 * y * pow(t, -3, p) % p) if t else None
            if P not in h[0]:
                continue
            for k in range(3):
                if Q in h[1]:
                    out.add((h[0][P], h[1][Q], k))
                Q = addu(1, Q, (0, p - 3), p)
    return out
import math


def sieve(case):
    t, m0, n0 = case
    sizes = []
    M, N = (35, 45)
    S = {(m, n, k) for m in range(M) for n in range(N) for k in range(3) if m % 5 == m0 and n % 5 == n0 and (m % 7 == [0, 1, -2 % 7][t]) and ((n + 3 * k) % 9 == [3, 1, 2][t])}
    for p in [11, 17, 19]:
        a, b = [len(orders(i, p)) for i in (0, 1)]
        C = allowed(p)
        L, R = (math.lcm(M, a), math.lcm(N, b))
        S = {(i, j, k) for m, n, k in S for i in range(m, L, M) for j in range(n, R, N) if (i % a, j % b, k) in C}
        M, N = (L, R)
        sizes.append(len(S))
        if not S:
            break
    return (bool(S), sizes)


# Test that G is not divisible by r modulo rational torsion.
def sat(i, l, p):
    pts = [(x, y) for x in range(p) for y in range(p) if (x ** 3 + curves[i][0] * x * x + curves[i][1] * x + curves[i][2] - y * y) % p == 0]
    B = {None}
    for A in pts:
        P = None
        for _ in range(l):
            P = addu(i, P, A, p)
        B.add(P)
    return not any((tuple((u % p for u in G[i])) == addu(i, J, T, p) for J in B for T in ([None] if not i else [None, (0, 3), (0, p - 3)])))
for i in (0, 1):
    for r, p in zip([2, 3, 5, 7], [[17, 19, 17, 5], [17, 5, 11, 23]][i]):
        assert sat(i, r, p)
for p, groups, gens in [(5, [7, 9], [7, 9]), (11, [7, 15], [7, 15]), (17, [20, 24], [10, 12]), (19, [24, 24], [6, 12])]:
    assert [count(i, p) for i in (0, 1)] == groups
    assert [len(orders(i, p)) for i in (0, 1)] == gens
assert orders(1, 5)[0, 3] == 3
assert [(x, y) for x in range(5) for y in range(5) if (x ** 6 - 6 * x ** 4 + 9 * x * x - 3 - y * y) % 5 == 0] == [(x, y) for x in range(1, 5) for y in (1, 4)]
assert len(candidates) == 10
remaining = []
for t, typ, j, m, n in candidates:
    ok, sizes = sieve((t, m, n))
    print('Center, column, j', t, typ, j, 'lifts through 11, 17, 19 until empty', sizes)
    if ok:
        remaining.append((t, typ, j))
assert remaining == [(1, 0, 0), (2, 1, 0), (0, 2, 0)]
print('Remaining', remaining)
