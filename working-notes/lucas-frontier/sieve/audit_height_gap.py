"""Exact arithmetic checks for height-gap.md. Run with Python 3.10+, assertions on.

The coefficient identities and signs are checked on polynomials, independently
of the parameter samples. These checks do not establish the analytic steps.
"""
from fractions import Fraction as Q
from math import ceil, isqrt
from itertools import product


def constants(d, r):
    h = r - d
    T = r*(r+1) + h*(h+1)
    L = 1 + Q(r, 2)
    g = Q(T, d+1)
    b = g + h*(2 + L/2 + Q(d, 2))/(d+1)
    # Entries are coefficients of 1, C and rho, in that order.
    E = (b + 1 + L + Q(d, 2) + 2*(h+1), g + 1 + 2*(h+1), g/2 + h + 1)
    J = (2*b + 1 + 2*L + d, 2*g + 2, g + d)
    return E, J


def table(d, s):
    t = s - 2
    return (9*s*s + (24*d+38)*s - d*d + 16*d + 17,
            4*s*s + (8*d+8)*s - 4*d*d + 4,
            18*t*t + (16*d+116)*t + 30*d*d + 48*d + 146,
            8*t*t + 32*t + 24*d*d + 16*d + 24)


def check_identities():
    # Both sides have degree at most two in each variable separately.
    # Equality at a 3 by 3 grid implies polynomial identity.
    for d, r in product(range(2, 5), range(6, 9)):
        E, J = constants(d, r)
        assert table(d, 2*r-d+1) == tuple(16*(d+1)*x for x in (E[0], E[2], J[0], J[2]))

    # Polynomials in d of degree <= 2. Check positivity for all d>=start
    # by expanding at start in powers of d-start.
    def positive(start, fn):
        a, b, c = [fn(start+i) for i in range(3)]
        quad = Q(a-2*b+c, 2)
        assert min(a, b-a-quad, quad) >= 0

    for i, factor in enumerate((6, 2, 12, 4)):
        positive(2 if i < 2 else 3,
                 lambda d: 16*(d+1)*factor*d - table(d, 2*d + (2 if i >= 2 else 0))[i])
    # A quadratic ax^2+bx+c divided by x^2 decreases if b*x + 2*c>=0.
    # For E evaluate at 2d. J has positive coefficients for d>=2.
    for i in (0, 1):
        def at_endpoint(d):
            a, b, c = [table(d, s)[i] for s in (0, 1, 2)]
            return 2*a + d*(4*b-3*a-c)
        positive(2, at_endpoint)
    for t, values in ((3, (Q(121, 6), Q(20, 3))), (5, (Q(97, 3), Q(32, 3)))):
        assert tuple(Q(v, 48) for v in table(2, t+2)[2:]) == values
        assert all(v*min(Q(1, 4), Q(4, t*t)) <= bound for v, bound in zip(values, (6, 2)))


def check_sample(d, eta):
    r = ceil(d/(2*eta) + Q(d-1, 2))
    h, s = r-d, 2*r-d+1
    D = s*eta-d+Q(1, 2)
    assert s-2 < d/eta <= s and s >= 2*d and 2*(h+1) >= d
    assert (r+1)**2 <= 2**(r+2)
    assert D >= Q(1, 2) and eta**2/D <= Q(2*d*d, s*s)
    E, J = constants(d, r)
    assert E[1] <= E[0] and J[1] <= J[0]
    for i, factor in enumerate((3, 3, 1)):
        assert E[i]*eta**2 <= factor*d*D
        assert J[i]*eta**2 <= factor*d


def check_series():
    # Recover f by coefficient comparison in f^2=F/m, not by binomial expansion.
    # Try repeated roots, off-circle roots, negative m and several common factors.
    count = 0
    for F in ((1, 1, 1), (1, -1, -1, 1), (4, 3, -7), (-2, 5, 12, 0, 7),
              (9, -5, -4), (16, -3, -13, 21, -7)):
        m = F[0]
        q = 4*abs(m)
        f = [Q(1)]
        for k in range(1, 40):
            a = Q(F[k] if k < len(F) else 0, m)
            f.append((a - sum(f[i]*f[k-i] for i in range(1, k)))/2)
            assert (q**k*f[k]).denominator == 1
        for r in range(2, 18):
            B = [(-1)**j*(2*j+1)*q**(r-j) for j in range(r+1)]
            for i in range(len(f)):
                b = sum(B[j]*f[i-j] for j in range(min(r, i)+1))
                assert (b*Q(q)**(i-r)).denominator == 1
                count += 1
    return count


def check_example():
    assert 2**14 < 3**9 < 2**15 and 2**28 < 5**14 < 2**35
    lo, hi = 56, 57
    assert hi < 4*28 < 4*35 < 3*lo
    assert hi < 4*42 == 3*lo  # W is strictly greater than lo.
    assert (84-hi)**2 > 12*hi and (84-lo)**2 < 16*lo
    # Directly test both homogeneous cyclotomic factors at small primes.
    a, b = 2**42*3**9, 5**14
    for p in (3, 5, 7, 11, 13, 17, 19):
        for v in (b, -b):
            n, rem = divmod(a**(p*p)-v**(p*p), a**p-v**p)
            assert rem == 0 and isqrt(n)**2 < n < (isqrt(n)+1)**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active.")
    check_identities()
    print("Coefficient table, endpoint polynomials and degree-two boundary verified")
    for degree in range(2, 102):
        for i in range(1, 101):
            check_sample(degree, Q(i, 200))
    print("10000 rational parameter checks")
    print(check_series(), "series and convolution denominator checks")
    check_example()
    print("Both weight splits, height threshold and 14 small prime-index values verified")
