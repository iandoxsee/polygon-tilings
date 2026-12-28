"""Audit the signed, explicit comparison in ExplicitComparison.lean.
Use Python 3.10+ in the directory containing target.py and symbol.py.
"""
from collections import Counter
from math import gcd
from target import matrix, mobius_factor
from symbol import jacobi

counts = Counter()


def check(P, C, a, m):
    r = 2**max(a-1, 0)
    A = mobius_factor(lambda n: matrix(P, -C, n)[0], 2**a*m)
    b = matrix(P, -C, 2*r)[1]
    v = C if a == 0 else (-C)**r
    assert A > 0 and A % 2 and gcd(A, v) == 1
    residue = -b*pow(v, -1, A) % A
    # Include all signed odd arguments in (-m,m) for small levels.
    # For larger levels include multiples of proper divisors.
    args = list(range(2-m, m, 2))
    if m > 21:
        args = sorted(set([1, -1, m-2, 2-m, -5, 5, -3, 3, m+2, -m-2]
                          + [d for d in args if gcd(d, m) > 1][:6]))
    middle = [j for j in range(m) if 6*j > m > 2*j and gcd(j, m) == 1]

    def parity(x):
        return sum((j*x)//m for j in middle) % 2

    for t in [residue-A, residue, residue+2*A]:
        assert (b+v*t) % A == 0
        # Check periodicity independently before reducing the indices of V.
        V = [2 % A, t % A]
        for _ in range(m):
            V.append((t*V[-1]-V[-2]) % A)
        assert V[m:m+2] == V[:2]

        def E(x, u):
            total = 1 + sum(V[abs(x)*i % m] for i in range(1, abs(u)//2+1))
            return total if u > 0 else -total

        for x in args:
            for u in args:
                if x % m == 0 or gcd(u, m) > 1:
                    continue
                z = E(x, u)
                if v % 4 == 3:
                    z *= E(x*((m+1)//2), u)
                lhs = jacobi(z, A)
                rhs = (-1)**(parity(x*u) ^ parity(x))
                assert lhs == rhs, (P,C,a,m,x,u,t,lhs,rhs)
                counts['comparisons'] += 1
                counts['negative x or u'] += x < 0 or u < 0
                counts['nonunit x'] += gcd(x, m) != 1
                counts['two factors'] += v % 4 == 3
                counts['negative symbol'] += lhs < 0
    counts['sequence and index pairs'] += 1


if __name__ == '__main__':
    for P,C in [(1,1), (1,3), (3,-1), (5,-3), (5,7), (7,-11), (9,-19), (11,13)]:
        assert P > 0 and P*P+4*C > 0 and P%2 and C%2 and gcd(P,C) == 1
        for a in range(5):
            for m in [*range(5,22,2), 25, 27, 35, 45, 63, 75, 105]:
                check(P,C,a,m)
    for label in sorted(counts):
        print(label, counts[label])
