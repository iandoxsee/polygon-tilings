"""Check the Lucas/Lehmer character identities. Python 3.10+, no dependencies."""
from itertools import product
from math import gcd, isqrt, prod
from random import Random

rng = Random(531927)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def lehmer(A, Q, n, modulus=0):
    terms = [0, 1]
    for j in range(2, n+1):
        term = (A if j % 2 else 1)*terms[-1] - Q*terms[-2]
        terms.append(term % modulus if modulus else term)
    return terms


def mobius(n):
    v = 1
    for p in range(2, n+1):
        if p*p > n:
            break
        if n % p == 0:
            n //= p
            v = -v
            if n % p == 0:
                return 0
    return -v if n > 1 else v


def signed_product(entries, ell):
    v = 1
    for x, e in entries:
        v = v*pow(x, e, ell) % ell
    return v


def exact(A, Q):
    terms = lehmer(A, Q, 360)
    cyclo = {1: 1, 2: 1}
    for m in range(3, len(terms)):
        f = prod(t for d, t in cyclo.items() if m % d == 0)
        assert f and terms[m] % f == 0
        cyclo[m] = terms[m] // f
    return terms, cyclo


def field(A, Q, k):
    # Small examples use the actual splitting and order conditions directly.
    for ell in range(2*k+1, 10000, 2*k):
        if not prime(ell) or (2*A*Q*(A-4*Q)) % ell == 0:
            continue
        roots = {x*x % ell: x for x in range(1, ell)}
        if A % ell not in roots or (A-4*Q) % ell not in roots:
            continue
        u, v = roots[A % ell], roots[(A-4*Q) % ell]
        g = (u+v)*pow(u-v, -1, ell) % ell
        for R in range(17, ell):
            if (ell-1) % R or not prime(R):
                continue
            s = (ell-1)//R
            if s % (2*k) or s % R == 0 or pow(g, s, ell) == 1:
                continue
            zeta = pow(g, s*pow(s, -1, R), ell)
            gamma = g*pow(zeta, -1, ell) % ell
            if pow(gamma, 2, ell) != 1:
                return ell, R, s, g, gamma, zeta
    raise ArithmeticError((A, Q, k))


def check(A, Q, k):
    ell, R, s, g, gamma, zeta = field(A, Q, k)
    M = ell-1
    assert pow(gamma, s, ell) == pow(zeta, R, ell) == 1
    F = lehmer(A, Q, M+1, ell)
    assert F[M:] == [0, 1]
    def chi(x):
        assert x % ell
        return pow(x, M//k, ell)

    def crt(u, v):
        return u+s*((v-u)*pow(s, -1, R) % R)

    checks = 0
    for a, r in product([1, 2, 6, 9, 12], [1, 2, 3]):
        T = next(p for p in range(3, R) if prime(p) and gcd(p, a*s) == 1)
        ds = [(d, mobius(a//d)) for d in range(1, a+1)
              if a % d == 0 and mobius(a//d)]
        masks = list(product((0, 1), repeat=r))
        for _ in range(40):
            u = [rng.randrange(s) for _ in range(r)]
            x = [rng.randrange(1, R) for _ in range(r)]
            z = prod(x) % R
            C = pow(gamma, prod(u), ell)
            shift, isolated = 1, 1
            for mask in masks:
                sign = (-1)**(r-sum(mask))
                v = [crt(b, y*T**j) for b, y, j in zip(u, x, mask)]
                # Direct recurrence on the indices of all subsets.
                val = signed_product(
                    ((F[d*prod(vj for vj, bit in zip(v, bits) if bit) % M],
                      e*(-1)**(r-sum(bits))) for d, e in ds for bits in masks), ell)
                shift = shift*pow(chi(val), sign, ell) % ell
                # Only the full subset remains on the right.
                w = C*pow(zeta, z*T**sum(mask), ell) % ell
                ans = signed_product(((pow(w, d, ell)-1, e) for d, e in ds), ell)
                isolated = isolated*pow(chi(ans), sign, ell) % ell
            assert shift == isolated
            checks += 1

    reflected = 0
    for h in (1, 2, 5, 12):
        for u in range(1-h, 1-h+min(s, 40), 2):
            C = pow(gamma, u % s, ell)
            if C*C % ell == 1:
                continue
            roots = {pow(g, j*h, ell) for j in (1, -1)}
            assert len(roots) == 2
            top = {w*pow(C, -1, ell) % ell for w in roots}
            bottom = {pow(w, -1, ell) for w in top}
            assert top.isdisjoint(bottom)
            for z in range(min(60, R)):
                if (z*z-h*h) % R == 0:
                    continue
                left, right = [], []
                for v in (z, -z):
                    t = crt(u, v)
                    den = F[(t-h) % M]*F[(t+h) % M] % ell
                    left.append(chi(den*pow(F[(t*t-h*h) % M], -1, ell)))
                    w = C*pow(zeta, v, ell) % ell
                    right.append(chi(prod(w-r0 for r0 in roots)))
                assert left[0]*right[1] % ell == left[1]*right[0] % ell
                reflected += 1
    return checks, reflected


if __name__ == "__main__":
    shifts = reflections = 0
    for A, Q in [(1, -1), (4, -1), (9, 2), (1, 2), (5, -2),
                 (-3, 2), (16, -4), (8, 1)]:
        terms, factors = exact(A, Q)
        for p, q in [(3, 5), (5, 7), (7, 11), (11, 13)]:
            assert terms[p*q] == factors[p*q]*terms[p]*terms[q]
        for k in (2, 3, 4, 5, 7):
            a, b = check(A, Q, k)
            shifts += a
            reflections += b
    print("8 parameter pairs, 5 exponents,", shifts, "shift checks,", reflections,
          "reflection checks")
