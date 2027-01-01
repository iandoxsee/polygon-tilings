"""Exact checks for shared-denominator.md. Run with python3 -B."""
from math import comb
from sympy import Poly, cancel, symbols, ZZ


def check_polynomials():
    z = symbols("z")
    count = 0
    for P, Q in [(1, -3), (3, 7), (2, -1), (4, 5)]:
        eps = 1 if (-Q) % 4 == 1 else -1
        for s in (-1, 1):
            for i in range(1, 5):
                eta = s * (z**i + z**(-i))
                R = eps * (2 + eta) if P % 2 == 0 else -1 + eps * eta
                B = P**2 - Q * (2 + eta)
                A = (B - R) / (4 * R)
                Ap = A.subs(z, z**2)
                U = (Ap - A**2 + 4*A*Ap)/2
                D = z**(3*i) * R * R.subs(z, z**2)
                d = Poly(cancel(D), z, domain=ZZ)
                assert d.degree() == 6*i and abs(d.LC()) == 1
                assert Poly((1-z**(12*i))**4, z, domain=ZZ).rem(d).is_zero
                assert Poly(cancel(D*A), z, domain=ZZ).degree() <= 6*i
                assert Poly(cancel(D**2*U), z, domain=ZZ).degree() <= 12*i
                count += 1
    return count


def budgets():
    count = 0
    for t in list(range(2, 251))+[2**k+j for k in (10, 100, 1000) for j in (-1, 0, 1)]:
        q = 256 * (2*t-1).bit_length()
        L = 24*t*q
        for h in (1, 2, 10**100):
            M = h*3*t*q*q//2
            n = L//(12*t)
            assert h * (n*L - 12*t*n*(n+1)//2) >= 8*M
            assert 2*h*L*(L-1).bit_length() <= M
            assert h*(L**3-L)//3 + 6*t*(t+1) <= 3100*M*t*t*q
            count += 1
    return count


def odd_branch(p, ell, v, m):
    # Synthetic roots y in Z[zetap], with independent changes of sign at
    # primes above ell, from a CRT involution in the split ring.
    assert (ell - 1) % p == 0
    modulus = ell**(v*(m+1))
    root = next(pow(k, (ell-1)*ell**(v*(m+1)-1)//p, modulus)
                for k in range(2, ell)
                if pow(k, (ell-1)//p, ell) != 1)
    assert pow(root, p, modulus) == 1 and root % ell != 1
    for i in range(1, p):
        z = pow(root, i, modulus)
        y = (-1)**i * (1 + ell**v * (1 + z + z**2))
        a = (y*y - 1) % modulus
        s = 1
        for j in range(1, m+1):
            cat = comb(2*j-2, j-1)//j
            c = (-1)**(j-1)*cat*pow(2, 1-2*j, modulus)
            s += c*pow(a, j, modulus)
        assert (s - (-1)**i*y) % modulus == 0
        assert (s*s-y*y) % modulus == 0
    return p-1


if __name__ == "__main__":
    assert __debug__
    print("Polynomial denominator and numerator checks", check_polynomials())
    print("Size checks", budgets())
    print("Split odd-place branch checks", sum(odd_branch(p, ell, v, m)
          for p, ell in ((17, 103), (31, 311)) for v in (1, 3) for m in (3, 8)))

