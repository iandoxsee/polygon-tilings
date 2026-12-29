"""Exact checks for balanced-pade.md. Python 3 with SymPy. No threshold inferred."""
from fractions import Fraction
from math import gcd, isqrt
from sympy import cyclotomic_poly, divisors, factorint, mobius, symbols, Poly
x = symbols('x')


def uv(P, Q, k):
    """Sums and divided differences by direct binary exponentiation."""
    if not k:
        return 0, 2
    u, v = uv(P, Q, k // 2)
    a, b = u*v, v*v - 2*Q**(k//2)
    return (a, b) if k % 2 == 0 else ((P*a+b)//2, (P*b + (P*P-4*Q)*a)//2)


def factor(P, Q, m, t):
    a, b = 1, 1
    for j in divisors(m):
        u, _ = uv(P, Q, t*j)
        if mobius(m//j) == 1:
            a *= u
        else:
            b *= u
    assert a % b == 0
    return a // b


def coeffs(f):
    return list(map(int, reversed(Poly(f, x).all_coeffs())))


def coordinates(m):
    c = coeffs(cyclotomic_poly(m, x))
    h = (len(c)-1)//2
    S = [Poly(2, x), Poly(1, x)]
    for _ in range(2, 2*h+1):
        S.append(S[-1]-S[-2]*x)
    f = c[h]*x**h + sum(c[j]*x**j*S[2*h-2*j] for j in range(h))
    g = coeffs(f)
    assert len(g) == h+1 and g[0] == 1 and f.sqf_part().degree() == h
    return c, g


def check_series(f):
    d = len(f)-1
    a = [Fraction(1)]
    for j in range(1, 2*d+7):
        b = Fraction(f[j] if j <= d else 0)
        a.append((b-sum(a[k]*a[j-k] for k in range(1, j))) / 2)
        assert (4**j*a[-1]).denominator == 1
        assert abs(a[-1]) <= 8**j * 2**d
    return len(a)-1


def check_coordinate(P, Q, m, t, c, g):
    disc = P*P-4*Q
    if isqrt(disc)**2 == disc:
        a = (P+isqrt(disc))//2
        b = P-a
        assert gcd(a, b) == 1 and a > abs(b)
        D, f = a**t, c
    else:
        D, b, f = uv(P, Q, t)[1]**2, Q, g
    assert gcd(D, b) == 1
    X = b**t
    z = sum(coef * X**j * D**(len(f)-1-j) for j, coef in enumerate(f))
    assert z == factor(P, Q, m, t) > 0
    return f is c, isqrt(z)**2 == z


def run():
    count = series = integer = squares = 0
    for m in range(3, 48):
        fac = factorint(m)
        if max(fac.values()) > 1:
            continue
        c, g = coordinates(m)
        series += check_series(c) + check_series(g)
        for P in range(1, 13):
            for Q in range(-11, 12):
                if not Q or gcd(P, Q) != 1 or P*P <= 4*Q:
                    continue
                for t in sorted({1, min(fac), m}):
                    rational, square = check_coordinate(P, Q, m, t, c, g)
                    count += 1
                    integer += rational
                    squares += square
    print(f'{count} identities, {integer} integral-root, {count-integer} irrational-root')
    print(f'{squares} actual squares in the sample, {series} series coefficients checked')


if __name__ == '__main__':
    run()
