"""Index 28. Adapted from audit_thirty_six.py, standard library only.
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
curves = [(-1, -2, 1), (14, 49, 49)]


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
    k = [9, 7][i]
    phi = x * psi(k) ** 2 - psi(k - 1) * psi(k + 1)
    return -lg(phi) * pow(2 * k * k, -1, 5) % 5

# Divide logs by 25 and 5 respectively. Divide heights by five.
G = [(0, 1), (-7, 7)]
L = []
C = []
for i in [0, 1]:
    k = [9, 7][i]
    x, y = mul(i, G[i], k)
    l = mod(-x / y / (5 ** (2-i) * k), 5)
    L.append(l)
    h = lam(i, *G[i]) + [F(1, 3) * lg(2), F(1, 4) * lg(2)+ F(1, 3)*lg(7)][i]
    C.append(mod(h, 5))
assert L == [3,4] and C == [4,0]
print('logs and heights',L,C)
candidates = []

# Reduce equation (2) in each of the three representative discs.
for t in [1, 2, 0]:
    for typ, dc in enumerate([F(-1, 4), F(1, 3),0]):
        sols = []
        for j in range(5):
            if t:
                x = t
                y = 1  # Disc step 25, so neither coordinate changes modulo 25.
                w = lam(0, x * x - 2, y) - lam(1, F(-7, x * x), F(7 * y, x ** 3)) + lg(x)
                m = ([0, -3, 2][t] + j * t * pow(L[0], -1, 5)) % 5
                n = ([0,1,4][t]) % 5
            else:
                w = -lam(1, 0, 7)
                m = -j * pow(L[0], -1, 5) % 5
                n = -2%5
            w += dc * lg(2) - F(1, 3) * lg(7) - C[0] * m * m + C[1] * n * n
            # Independently subtract the known solution in this disc.
            u0 = [0, F(-1, 4), F(1, 3)][t]
            m0 = [0, -3, 2][t]
            assert mod(w, 5) == mod(2*(dc-u0)-4*(m*m-m0*m0), 5)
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
                Q = (0, 7 * y % p)
            else:
                if (t ** 6 - 7 * t ** 4 + 14 * t * t - 7 - y * y) % p:
                    continue
                P = ((t * t - 2) % p, y)
                Q = (-7 * pow(t, -2, p) % p, 7 * y * pow(t, -3, p) % p) if t else None
            if P not in h[0]:
                continue
            if Q in h[1]:
                out.add((h[0][P], h[1][Q]))
    return out
import math

# Rank one and trivial rational torsion come from the GP script.
# Failure of divisibility at one prime of good reduction suffices.
def sat(i, r, p):
    a,b,c = curves[i]
    Gp = tuple(x%p for x in G[i])
    for x in range(p):
        for y in range(p):
            if (x**3+a*x*x+b*x+c-y*y)%p:
                continue
            T = None
            for _ in range(r):
                T = addu(i,T,(x,y),p)
            if T == Gp:
                return False
    return True

for i in range(2):
    for r,p in zip([2,3,5,7], [[13,5,3,17],[13,11,3,5]][i]):
        assert sat(i,r,p)

for p,groups,gens in [(3,[5,5],[5,5]), (5,[9,7],[9,7]),
                      (11,[15,9],[15,9]), (71,[72,72],[36,18]),
                      (127,[120,120],[60,30])]:
    assert [count(i,p) for i in (0,1)] == groups
    assert [len(orders(i,p)) for i in (0,1)] == gens

assert [(x,y) for x in range(5) for y in range(5)
        if (x**6-7*x**4+14*x*x-7-y*y)%5==0] == [
        (x,y) for x in range(1,5) for y in (1,4)]
assert mul(0,G[0],3)==(-1,-1) and mul(0,G[0],2)==(2,1)
assert mul(1,G[1],4)==(F(-7,4),F(7,8)) and mul(1,G[1],2)==(0,-7)
assert len(candidates)==11

def sieve(case):
    t, _, _, m, n = case
    S = {(x, y) for x in range(m, 45, 5) for y in range(n, 35, 5)
         if (x%9, y%7) == ([0, -3%9, 2][t], [5, 1, 4][t])}
    M, N = 45, 35
    sizes = []
    for p in [3, 11, 71, 127]:
        P, Q = len(orders(0, p)), len(orders(1, p))
        A, B = math.lcm(M, P), math.lcm(N, Q)
        C = allowed(p)
        S = {(x, y) for a, b in S for x in range(a, A, M)
             for y in range(b, B, N) if (x%P, y%Q) in C}
        M, N = A, B
        sizes.append(len(S))
    return sizes


sizes = [sieve(case) for case in candidates]
for case, counts in zip(candidates, sizes):
    print(case, 'lift counts', counts)
assert [sum(n > 0 for n in stage) for stage in zip(*sizes)] == [5, 4, 4, 3]
kept = [case[:3] for case, row in zip(candidates, sizes) if row[-1]]
assert kept == [(1, 0, 0), (2, 1, 0), (0, 2, 0)]
print('Remaining', kept)
