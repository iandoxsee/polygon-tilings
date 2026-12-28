"""Exact checks for the squared weights 2 times an odd rational unit.

Requires Python 3.10+ with SymPy. Run with assertions enabled.
"""
from functools import reduce
from itertools import combinations
from math import gcd

from sympy import Poly, QQ, Symbol, ZZ, cyclotomic_poly
from sympy.polys.rings import ring


def odd_pairs(n):
    # Arithmetic in F_2[z]/Phi_n, with coefficient bits packed into integers.
    F = cyclotomic_poly(n, polys=True)
    d = F.degree()
    mod = sum((int(F.nth(i)) % 2) << i for i in range(d+1))
    powers = [1]
    for _ in range(1, n):
        v = powers[-1] << 1
        if v >> d:
            v ^= mod
        powers.append(v)

    def trace(i):
        return powers[i % n] ^ powers[-i % n]

    return {(i, j) for i in range(1, n//2+1) for j in range(1, n//2+1)
            if trace(i) ^ trace(i+j) ^ trace(i-j) == trace(2*j)}


for o in (1, 3, 5, 7):
    pairs = odd_pairs(105*o)
    assert pairs == {(a*o, b*o) for a, b in [
        (15, 30), (30, 45), (45, 15),
        (21, 14), (21, 49), (42, 7), (42, 28),
        (35, 21), (35, 42)]}
    print('odd modulus', 105*o, len(pairs), 'pairs')

R, z, y, t = ring('z,y,t', ZZ)


def check(n, positions):
    M = R.from_expr(cyclotomic_poly(n, Symbol('z')))

    def red(A):
        return A.rem(M)

    def trace(i):
        return 2 + y*red(2 + z**i + z**(n-i))

    def extend(P, c, target):
        # Eliminate X via X^2-dX+f. First reduce P(X) to AX+B.
        d = red(c*target)
        f = red(c*c + target*target - 4)
        co = [R.zero for _ in range(P.degree(t)+1)]
        for (a, b, j), v in P.items():
            co[j] += v*z**a*y**b
        A = B = R.zero
        for coeff in reversed(co):
            A, B = red(A*d+B), red(coeff-A*f)
        return red(A*red(A*f+B*d)+B*B)

    def test(L):
        P = t-trace(L[0])
        for i in L[1:-2]:
            P = extend(P, trace(i), t)
        P = extend(P, trace(L[-2]), trace(L[-1]))
        assert P and P.degree(t) == 0 and P.degree(z) < M.degree(z)
        # Rational y must be a zero of every cyclotomic coordinate.
        coords = [Poly.from_dict({b: v for (a, b, j), v in P.items() if a == k},
                                 Symbol('y'), domain=QQ)
                  for k in range(M.degree(z))]
        G = reduce(Poly.gcd, coords)
        assert G and not any(root > 0 for root in G.ground_roots()), (n, L, G)
        return G.degree()

    seen = set()
    degrees = []
    for size in range(4, len(positions)+1):
        for S in combinations(positions, size):
            # Identify a subset with each Galois image, also using inversion.
            L = min(tuple(sorted(min(i*j % n, -i*j % n) for i in S))
                    for j in range(1, n) if gcd(j, n) == 1)
            if L not in seen:
                seen.add(L)
                degrees.append(test(L))
    print(n, positions, len(seen), 'tests, largest gcd degree', max(degrees),
          flush=True)


check(24, [1, 5, 7, 11, 6])
check(16, [1, 3, 5, 7, 4])
check(20, [4, 8, 2, 6, 5])
check(28, [3, 11, 8, 6])
check(60, [3, 27, 8, 28, 22, 2])
check(60, [5, 25, 12, 24, 6, 18, 15])
