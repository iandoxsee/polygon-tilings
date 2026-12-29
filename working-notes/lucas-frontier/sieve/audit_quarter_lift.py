"""Rebuild the finite tables of quarter-lift.md. Python 3.10+, standard library."""
from math import gcd, isqrt
from itertools import product


def J(y, r):
    return sum(y*j//r for j in range(1, r//4+1)) % 2


def lam(y, r):
    bit = 0
    for l in (3, 5, 7):
        while r % l == 0:
            assert y % l
            bit ^= pow(y, (l-1)//2, l) != 1
            r //= l
    assert r == 1
    return bit


def check(y, e, r):
    return J(y, r) == e * lam(y, r)


def row(c, e, d, v):
    M = d * 5**v
    # Retain the original Jacobi modulus, use the proven period for the floors.
    u = M % 160
    digits = []
    for a in range(5):
        b = next(b for b in range(10) if d*b % 5 == a and (c+b) % 2)
        if J(c+b*u, 5*u) == e * lam(c+b*M, 5*M):
            digits.append(str(a))
    return ''.join(digits)


def tables():
    for e in [0, 1]:
        keep = [y for y in range(1, 210, 2) if gcd(y, 105) == 1
                and all(check(y, e, r) for r in range(1, 106) if 105 % r == 0)]
        print("Initial", e, keep)
        assert keep == [1, 97 if e else 113]
    for (c, e), v in product([(1, 0), (1, 1), (8, 0), (-8, 1)], range(1, 9)):
        vals = [row(c, e, d, v) for d in [1, 3, 7, 21]]
        print(c, e, v, *vals)
        assert set.intersection(*map(set, vals)) == {'0'}
    for p, r in [(5, 9), (7, 9), (9, 7)]:
        assert (J(r, p) ^ (J(r, 3) if p == 9 else 0)) == 1
        assert lam(r, 3 if p == 9 else p) == 0


def samples():
    count = 0
    for t in range(-31, 32, 2):
        for A in range(2, 150, 4):
            if A <= 4*t or gcd(A, t) != 1:
                continue
            w = [0, 1, 1, A-t, A-2*t]
            for j in range(5, 130):
                w.append((A-2*t)*w[-2]-t*t*w[-4])
            for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
                n = p
                while n <= 129:
                    x, rem = divmod(w[n], w[n//p])
                    assert not rem and x % 2
                    while x % p == 0:
                        x //= p
                    if n > 3:
                        assert isqrt(x)**2 != x, (t, A, n)
                        count += 1
                    n *= p
    print('Lehmer prime-power checks', count)


if __name__ == '__main__':
    assert __debug__
    tables()
    samples()
