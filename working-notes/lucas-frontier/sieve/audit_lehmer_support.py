"""Local arithmetic checks for lehmer-support.md. Python 3.10+ and SymPy."""
from math import gcd, isqrt, log, prod, sqrt

from sympy import cyclotomic_poly, divisors, factorint, jacobi_symbol, primerange


def lehmer_terms(A, Q, end):
    w = [0, 1, 1, A - Q, A - 2*Q]
    for n in range(5, end+1):
        w.append((A - 2*Q)*w[n-2] - Q*Q*w[n-4])
    return w


def odd_mod(A, Q, n, m):
    """Compute W_n mod m at odd n using powers of the recurrence matrix."""
    assert n > 0 and n % 2
    a, b, c, d = A - 2*Q, -Q*Q, 1, 0
    x, y, k = A - Q, 1, (n-1)//2
    while k:
        if k % 2:
            x, y = (a*x + b*y) % m, (c*x + d*y) % m
        a, b, c, d = ((a*a + b*c) % m, b*(a+d) % m,
                      c*(a+d) % m, (b*c + d*d) % m)
        k //= 2
    return y


def check_factors():
    # Evaluate homogeneous cyclotomic factors using the even power sums.
    end = 120
    coeff = {n: list(map(int, cyclotomic_poly(n, polys=True).all_coeffs()))
             for n in range(3, end+1)}
    cases = signs = orders = 0
    for A, Q in [(73, 4), (5, 3), (1, 2), (10, -3), (7, -1), (11, 2),
                 (25, 6), (3, 2), (11, -2), (2, -1), (11, 4)]:
        assert gcd(A, Q) == 1
        w = lehmer_terms(A, Q, end)
        trace = [2, A - 2*Q]
        for _ in range(2, end//2+1):
            trace.append((A-2*Q)*trace[-1] - Q*Q*trace[-2])
        factors = {}
        for n, row in coeff.items():
            h = (len(row)-1)//2
            C = row[h]*Q**h + sum(row[j]*Q**j*trace[h-j] for j in range(h))
            factors[n] = C
            assert C and gcd(C, Q) == 1
            assert prod(factors[u] for u in divisors(n) if u > 2) == w[n]
            assert A < 4*Q or C > 0
            cases += 1
            for p, e in factorint(n).items():
                if p > 2 and n//p**e > 2 and C % p:
                    assert C % p == 1
                    signs += 1
            for q in primerange(2, 150):
                if C % q:
                    continue
                H = n
                while H % q == 0:
                    H //= q
                assert (q-1) % H == 0 or (q+1) % H == 0
                if H > 2:
                    assert A*(A-4*Q) % q and w[H] % q == 0
                    assert all(z % q for z in w[1:H])
                orders += 1
    print(f'Cyclotomic products {cases}, Frobenius congruences {signs}, local orders {orders}')


def check_real_tests():
    # Include both twists. Use actual W_d and test opposite residues modulo d
    # through their integer representatives in a fixed class modulo four.
    tested = pairs = 0
    for A, Q in [(11, 2), (13, 2), (10, 1), (11, 1), (19, 3)]:
        for a, q in [(A, Q), (A-4*Q, -Q)]:
            assert a > 0 and a-4*q > 0 and gcd(a, q) == 1
            step, r = (4, 1) if q % 2 == 0 else (192, 7 if a % 4 == 3 and q % 4 == 1 else 5)
            w = lehmer_terms(a, q, 2000)
            for d in range(r, len(w), step):
                if d > 3:
                    assert w[d] % 4 == 3
                    tested += 1
            for d in primerange(5, 200):
                if d % step != r:
                    continue
                m = w[d]
                assert m > 0 and gcd(m, q) == 1

                def sign(j, exponent):
                    top = odd_mod(a, q, j**exponent, m)
                    bot = odd_mod(a, q, j**(exponent-1), m)
                    return jacobi_symbol(top*pow(bot, -1, m), m)

                for j in (1, 3, 5, 7, 9):
                    if j % d:
                        other = (2*d - j) % (4*d)
                        assert other % 4 == j % 4 and (other+j) % d == 0
                        for exponent in (1, 2, 3, 6):
                            s = sign(j, exponent)
                            assert s in (-1, 1) and sign(other, exponent) == -s
                            pairs += 1
    print(f'Real progression checks {tested}, opposite Jacobi pairs {pairs}')


def check_gap():
    assert 73*57 == 4161 and 65**2 - 4161 == 8**2
    assert all(isqrt(n)**2 != n for n in (73, 57, 4161))
    assert 73 % 8 == 1
    g = (65-sqrt(4161))/8
    f = log(4)/log(4/g)
    assert round(100*f, 2) == 33.24 and round(100*(0.5-f), 2) == 16.76
    print(f'A = 73, Q = 4. Finite share {f:.8f}, original gap {0.5-f:.8f}, split gap 0')


if __name__ == '__main__':
    check_factors()
    check_real_tests()
    check_gap()
