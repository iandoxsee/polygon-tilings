"""Exact sample inequalities and diagrams. No asymptotic conclusions."""
from math import gcd, prod
from fractions import Fraction as R
from itertools import product
from sympy import primefactors, totient
from mpmath import mp
mp.dps = 50

def variance(n, H):
    primes = primefactors(n)
    rho = R(int(totient(n)), n)
    b = [int(gcd(i, n) == 1) for i in range(n)]
    s = sum(b[i % n] for i in range(H))
    v = 0
    for j in range(n):
        v += s*s
        s += b[(j+H) % n]-b[j]
    c = sum((H-d)*prod(R(p-2+int(d % p == 0), p) for p in primes)
            for d in range(1, H))
    assert R(v, n) == H*rho + 2*c <= H*rho + (H*rho)**2

def first(n):
    a = [i for i in range(1, 12) if gcd(i, n) == 1]
    j = []
    for i in a:
        b = n//(5*i) + 1
        while gcd(b, n) > 1:
            b += 1
        j.append(b)
    assert all(gcd(b, n) == 1 and (5*i*b > n) == (s >= t)
               for s, i in enumerate(a) for t, b in enumerate(j))
    return j

def shifts(n):
    x = mp.acos(1/(2*mp.sqrt(3)))/mp.pi
    k = int(n*x)
    assert abs(n*x-mp.nint(n*x)) > mp.mpf('1e-20')
    a = [1, 2, 5, 9]
    for j in range(k, 0, -1):
        if gcd(j*(j+1),n) != 1:
            continue
        def val(i):
            return [min(i*r % n, -i*r % n) <= k for r in a]
        if val(j) != val(j+1) and val(j)[1:] == val(j+1)[1:]:
            return j
    return 0

if __name__ == '__main__':
    pairs = list(product(range(3, 321), [1, 4, 17, 32]))
    for n,h in pairs:
        variance(n,h)
    print(len(pairs), 'complete periods')
    for n in range(1000000, 1001000):
        first(n)
    assert first(1009*1013)[-5:] == [29204,25553,22714,20443,18584]
    print('1001 triangular matrices')
    assert shifts(211) == 85
    print('isolated unit steps in sample', sum(bool(shifts(n)) for n in range(211, 503)))
