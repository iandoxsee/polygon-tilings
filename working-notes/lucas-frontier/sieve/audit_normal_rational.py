"""Finite checks of the rational-power formulas by direct binomial expansion."""
from fractions import Fraction as Q
from math import factorial, prod


def expand(F, p, q, N):
    """Expand (1 + U)^(p/q) through degree N with U = F - 1."""
    f = [Q(0)] * (N + 1)
    power = [1] + [0] * N
    weight = Q(1)
    for k in range(N + 1):
        for i in range(k, N + 1):
            f[i] += power[i] * weight
        power = [sum(power[i-j] * F[j] for j in range(1, min(i+1, len(F))))
                 for i in range(N + 1)]
        weight *= (Q(p, q) - k) / (k + 1)
    return f


def det(M):
    """Exact elimination with row swaps, including empty and singular input."""
    M = [row[:] for row in M]
    z = Q(1)
    for i in range(len(M)):
        pivot = next((t for t in range(i, len(M)) if M[t][i]), None)
        if pivot is None:
            return Q(0)
        if pivot != i:
            M[pivot], M[i] = M[i], M[pivot]
            z = -z
        z *= M[i][i]
        for j in range(i+1, len(M)):
            w = M[j][i] / M[i][i]
            for l in range(i+1, len(M)):
                M[j][l] -= w * M[i][l]
    return z


def valuation(x, r):
    assert x
    def order(m):
        u = 0
        while m % r == 0:
            u += 1
            m //= r
        return u
    return order(x.numerator) - order(x.denominator)


def pair(f, a, b, q, exact):
    M = [[f[i-j] if i >= j else Q(0) for j in range(b+1)]
         for i in range(a+1, a+b+1)]
    B = [(-1)**(b+j) * det([row[:j]+row[j+1:] for row in M]) for j in range(b+1)]
    C = [sum(B[j]*f[k-j] for j in range(min(k, b)+1)) for k in range(a+b+2)]
    A = C[:a+1]
    assert all(x == 0 for x in C[a+1:-1])
    if exact:
        assert A[-1] and B[-1] and B[0] and C[-1]
    for poly in (A, B):
        for i, x in enumerate(poly):
            assert q**(2*(a*b+i)) % x.denominator == 0
    return A, B


def audit():
    blocks = valuations = singular = pairs = adjacent = 0
    for F in ([1, 1], [1, -2, 0, -4, 9], [1, 0, 1], [1, 3, 5, -1], [1, -5, 2]):
        for p in (0, 1, 2, 5, 11):
            for q in (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15):
                f = expand(F, p, q, 11)
                primes = [r for r in (2, 3, 5) if q % r == 0 and p*F[1] % r]
                for s in range(7):
                    for k in range(7):
                        t = det([[f[s+i-j] if s+i >= j else Q(0) for j in range(k)]
                                 for i in range(k)])
                        ratio = prod(factorial(s+i)//factorial(i) for i in range(k))
                        z = t * q**(s*k) * ratio
                        assert z.denominator == 1 and (z - (p*F[1])**(s*k)) % q == 0
                        blocks += 1
                        singular += int(t == 0)
                        for r in primes:
                            assert valuation(t, r) == -s*k*valuation(q, r) - valuation(ratio, r)
                            valuations += 1
                table = {}
                for a in range(6):
                    for b in range(6):
                        A, B = table[a,b] = pair(f, a, b, q, primes)
                        pairs += 1
                        if a and b and primes:
                            L, D = table[a-1,b-1]
                            T = [Q(0)]*(a+b)
                            for u, v, sign in ((A, D, 1), (L, B, -1)):
                                for i, x in enumerate(u):
                                    for j, y in enumerate(v):
                                        T[i+j] += sign * x * y
                            assert T[-1] and not any(T[:-1])
                            adjacent += 1
    print(f'{blocks} determinant congruences including {singular} singular blocks')
    print(f'{valuations} exact prime valuations')
    print(f'{pairs} signed-minor pairs and coefficient denominators')
    print(f'{adjacent} adjacent nonzero monomial determinants')


if __name__ == '__main__':
    audit()
