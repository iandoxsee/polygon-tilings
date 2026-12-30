"""Exact finite checks of conductor projection and two binary layers.
Rational angles avoid grid boundaries and model only the sign identities.
"""
from math import isqrt


def folded(x, n):
    r = x % n
    return min(r, n-r)


def signs(i, n, angle, center):
    a = folded(i, n)
    b = folded(angle, 1009)
    assert 1009*a != n*b
    # Negative signs of Z, and of E_3.
    return (int(1009*a < n*b) ^ int(center*a < n) ^ int(center == 3),
            int(3*a > n))


def projected(p, q):
    N = p*q
    inv = pow(p, -1, q)
    tests = 0
    for angle in (31, 112, 347, 405, 494):
        for center in (3, 6):
            for i in range(1, q//2+1):
                f = R = 0
                for j in range(i, N, q):
                    if j % p:
                        x, y = signs(j, N, angle, center)
                        f ^= x
                        R ^= y
                A, B = signs(i, q, p*angle, center)
                C, D = signs(i*inv, q, angle, center)
                assert (f, R) == (A ^ C, B ^ D)
                tests += 1
    return tests


def layered(r, u):
    # Only the top two powers of X survive in F_(2^r)[X]/X^u.
    # Multiplication by 1+X sends (a,b) to (a,b+a).
    n = 1 << r
    top = [((a | (b << r)) << (r*(u-2))) for a in range(n) for b in range(n)]
    mask = (1 << (r*u))-1
    tau = lambda v: (v ^ (v << r)) & mask
    assert len(set(top)) == n*n
    assert sum(tau(v) == v for v in top) == n
    assert all(tau(tau(v)) == v for v in top)


if __name__ == '__main__':
    primes = [p for p in range(5, 141) if all(p % i for i in range(2, isqrt(p)+1))]
    print('Lifted sign pairs checked', sum(projected(p, q) for p in primes
                                          for q in primes if q % 4 == 3 and p < q))
    for r in range(2, 8):
        for u in (2, 4, 8, 16):
            layered(r, u)
    print('Two-layer models checked', 24)
