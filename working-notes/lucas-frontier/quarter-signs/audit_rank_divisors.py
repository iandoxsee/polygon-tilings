"""Independent integer check of equation (1) in rank-divisors.md.

A first rank is unnecessary for this step. Run with Python 3.10+.
"""
from math import gcd, prod
from collections import Counter


def prime(p):
    return p > 1 and all(p % j for j in range(2, p))


def divisors(n):
    return [j for j in range(1, n+1) if n % j == 0]


def U(P, Q, n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, P*b-Q*a
    return a


def integer_factor(P, Q, k, q):
    n = k*q
    support = [p for p in divisors(k) if prime(p)] + [q]
    top, bottom = 1, 1
    for j in divisors(n):
        if sum(j % p == 0 for p in support) % 2:
            bottom *= U(P, Q, n//j)
        else:
            top *= U(P, Q, n//j)
    C, rem = divmod(top, bottom)
    assert rem == 0
    return C


def order(P, Q, l):
    if (P*P-4*Q) % l == 0:
        return 1
    return next(j for j in range(1, l+2) if not U(P, Q, j) % l)


def run():
    counts = Counter()
    pairs = [(1,2), (1,3), (2,3), (1,7), (3,7), (4,5), (5,7)]
    for q in filter(prime, range(5, 74)):
        for sign in (-1, 1):
            for k in divisors(q-sign):
                if k < 3 or any(k % (j*j) == 0 for j in range(2, k+1)):
                    continue
                for P, Q in pairs:
                    C = integer_factor(P, Q, k, q)
                    for l in filter(prime, range(3, 99, 2)):
                        if l == q or Q % l == 0:
                            continue
                        d = order(P, Q, l)
                        mod = Counter(min(j%d, -j%d) for j in divisors(k))
                        if d % q == 0 or any(v % 2 for v in mod.values()):
                            continue
                        assert pow(C, (l-1)//2, l) == 1
                        counts['q-1' if sign == 1 else 'q+1'] += 1
                        counts['nonunits'] += int(gcd(d, k) > 1)
                        counts['outside neighbors'] += int(d > 2 and q%d not in (1, d-1))
    print('Integer reductions', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
