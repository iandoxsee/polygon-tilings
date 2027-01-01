"""Integer checks for jacobi-dyadic.md. Python 3.10+, with check_transfer.py."""
from itertools import product
from math import prod
from check_transfer import primes, terms, witness

def jacobi(x, n):
    assert n > 0 and n & 1
    x %= n
    result = 1
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5):
                result *= -1
        if x % 4 == n % 4 == 3:
            result *= -1
        x, n = n % x, x
    return result if n == 1 else 0

def cyclo(u, d, h=1):
    factors = [(d, 1)]
    for p in primes(d):
        factors += [(j // p, -sign) for j, sign in factors]
    num = prod(u[j*h] for j, sign in factors if sign == 1)
    den = prod(u[j*h] for j, sign in factors if sign == -1)
    assert num % den == 0
    return num // den

def check_table():
    count = negative = 0
    for p, q in ((18, 5), (42, 5), (26, 41), (2, -1), (6, 7), (4, 3),
                 (2, -5), (31, 16), (1, -16), (5, 4), (7, 8)):
        u = terms(p, q, 480)
        for m in range(15, 201, 2):
            if len(primes(m)) < 2:
                continue
            for ell in primes(m):
                l = m
                while l % ell == 0:
                    l //= ell
                corr = primes(l)[0] if len(primes(l)) == 1 else 1
                prev = 1
                h = 1
                while h*m <= 480:
                    n, t = h*m, u[h*l] // u[h]
                    b = jacobi(cyclo(u, l, h) * (corr if pow(q, h, 4) == 1 else 1), ell)
                    assert b == jacobi(t, cyclo(u, m, h))
                    if h > 1:
                        assert prev == jacobi(t, cyclo(u, m, h//2))
                    count += 1
                    if b * prev == -1:
                        assert jacobi(t, cyclo(u, n)) == -1 and witness(p, q, u, n)
                        negative += 1
                    h *= 2
                    prev = b
    print("Sampled symbol cases", count, "negative differences verified", negative)

def check_families():
    for ell, g, order, c, pairs in [
        (31, 7, 15, 18, [(42, 5), (26, 41)]),
        (379, 14, 63, 368, [(18, 5), (38, 41), (31, 16)])]:
        assert primes(ell) == (ell,)
        assert pow(g, order, ell) == 1
        assert all(pow(g, order//r, ell) != 1 for r in primes(order))
        assert (g+1)**2 % ell == g*c % ell
        assert all((p*p-c*q) % ell == 0 for p, q in pairs)
    assert pow(11, 2, 15) == 1 and pow(2, 4, 15) == 1
    for a, z in enumerate([29, 18, 3, 2]):
        y = pow(7, 2**a, 31)
        assert (pow(y, 11, 31)-1)*pow(y-1, -1, 31) % 31 == z
        assert jacobi(z, 31) == (-1)**(a+1)
    assert pow(2, 6, 63) == 1 and pow(25, 2, 63) == 58 and pow(25, 3, 63) == 1
    for a, pair in enumerate([(164,32), (315,330), (178,29), (204,141), (334,76), (40,243)]):
        y = pow(14, 2**a, 379)
        assert tuple(pow(y, j, 379)-1 for j in [25, 58]) == pair
        assert jacobi(prod(pair), 379) == (-1)**(a+1)
    count = 0
    for k in range(2, 6):
        for data in product(list(product([1, -1], [1, 2, 3])), repeat=k):
            if sum(e*(c+1) for e, c in data) % 3:
                continue
            count += 1
            factors = [1]
            for e, c in data:
                factors = [(f*pow(25, e*j, 63)) % 63 for f in factors for j in [c-1, c]]
            assert {f for f in factors if factors.count(f) % 2} == {25,58}
    print("Both finite field tables and", count, "admissible signed exponent patterns passed")
    assert jacobi(41, 31) == 1
    for p, q in [(42, 5), (26, 41)]:
        u = terms(p, q, 31*41*4)
        for a in range(3):
            n = 2**a*31*41
            assert witness(p, q, u, n)
    print("Six direct checks at n = 1271, 2542, 5084 passed")

if __name__ == "__main__":
    assert __debug__
    check_table()
    check_families()
