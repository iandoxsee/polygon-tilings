"""Check the displayed examples and the sign projection on a small sample.

No external packages. The direct side uses only integer sine sign bits at N.
"""
from math import gcd


def primes(n):
    factors = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def count(p, M, c, x):
    return sum(p < 3*(x*j % p) < 2*p for j in range(1, M//c+1)
               if gcd(j, M) == 1) % 2


def check(p, B):
    M = 2*p*B
    N = 2*M
    H = N
    while H % p == 0:
        H //= p
    r = 1+2*H*(2*pow(2*H, -1, p) % p)
    assert r % p == 3 and r % (2*H) == 1
    extra = [q for q in primes(B) if q not in (2,p)]
    units = [j for j in range(1,M) if gcd(j,N)==1]
    lifts = [[] for _ in range(p)]
    for a in units:
        if 2*a < M:  # one lift to N per sign pair of units modulo M
            lifts[min(a%p, p-a%p)].append(a)

    def sign(y):
        return (r*y//N+y//N) % 2

    tests = 0
    for c in (3,6):
        # Direct projections of symmetric discrepancies at conductor N.
        def quarter(y):
            z = y % N
            return 4*min(z,N-z)<N

        def discrepancy(j):
            return (quarter(j) != quarter(3*j)) if c == 6 else N < 6*j < 2*N

        selected = [j for j in units if discrepancy(j)]
        rows = [count(p,M,c,x) for x in range(p)]
        for q in [2]+extra:
            inv = pow(q,-1,p)
            rows = [rows[x] ^ rows[x*inv%p] for x in range(p)]
        assert any(rows)
        for x in range(1,(p+1)//2):
            actual = sum(sign(a*j) for a in lifts[x] for j in selected) % 2
            assert actual == rows[x], (p,B,c,x,actual,rows[x])
            tests += 1
    return tests


if __name__ == '__main__':
    for B, expected in ((1, '101'),(5, '110'),(55, '101'),(715, '000')):
        bits = ''.join(str(count(7,14*B,3,x)) for x in (1,2,4))
        assert bits == expected
        print(f'M = {14*B:5d}, p = 7, c = 3, bits {bits}')
    assert all(count(17,34238,3,x)==count(17,34238,3,2*x) for x in range(1,17))
    print('M = 34238, p = 17, c = 3, invariant under doubling')

    cases = [(p,B) for p in [7,11,19,23,31,43] for B in range(1,81)
             if B%3 and 2*p*B < 1400 and
             all(any(pow(q,k,p) in (2,p-2) for k in range(p))
                 for q in primes(B) if q not in (2,p))]
    tests = sum(check(p,B) for p,B in cases)
    print(len(cases), 'pairs (p,B),', tests, 'projected parity checks')
