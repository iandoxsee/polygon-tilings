"""Local audit of the Lucas reduction in the quadratic algebra modulo ell^2.

Uses no factorization of U_n or cyclotomic inversion. At split primes the
algebra keeps both branches together. At inert primes it has residue field
of size ell^2. Neither case needs a choice of a square root.
"""
from collections import Counter
from functools import cache
from math import gcd, isqrt


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


@cache
def primes(n):
    return tuple(i for i in divisors(n) if len(divisors(i)) == 2)


def primitive(x, m, powers):
    return powers[x * m] and all(not powers[x * (m // p)] for p in primes(m))


def trial(P, Q, ell, delta, count):
    # Work in (Z/ell²)[A]/(A²−PA+Q), with g=A²/Q.
    modulus = ell * ell
    one, zero = (1, 0), (0, 0)

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c - Q*b*d) % modulus, (a*d + b*c + P*b*d) % modulus)

    def power(x, j):
        z = one
        while j:
            if j & 1:
                z = mul(z, x)
            x = mul(x, x)
            j //= 2
        return z

    def diff(x, y):
        return ((x[0] - y[0]) % modulus, (x[1] - y[1]) % modulus)

    def equal_mod_ell(x, y):
        return (x[0] - y[0]) % ell == (x[1] - y[1]) % ell == 0

    def unit(x):
        a, b = x
        return (a*a + P*a*b + Q*b*b) % ell != 0

    g = (modulus - 1, P * pow(Q, -1, modulus) % modulus)
    split = pow(delta, (ell - 1)//2, ell) == 1
    limit = ell - 1 if split else ell + 1
    # Compute the first index from the recurrence alone.
    u = [0, 1]
    while u[-1] % ell:
        u.append((P*u[-1] - Q*u[-2]) % modulus)
        assert len(u) <= limit + 1
    d = len(u) - 1
    assert limit % d == 0
    count["split primes" if split else "inert primes"] += 1
    if delta > 0 and isqrt(delta)**2 == delta:
        count["rational root cases"] += 1
    if delta < 0:
        count["nonreal root cases"] += 1
    # Include proper orders where n/d has multiple different prime factors.
    factors = [1, 2, 3, 4, 5, 6, 10, 12, 15]
    size = d * max(factors)
    while len(u) <= size:
        u.append((P*u[-1] - Q*u[-2]) % modulus)
    gs = [one]
    for _ in range(size):
        gs.append(mul(gs[-1], g))
    residues = [equal_mod_ell(x, one) for x in gs]
    for j in range(1, size + 1):
        assert residues[j] == (u[j] % ell == 0) == (j % d == 0)
        assert (gs[j] == one) == (u[j] == 0)
    count["recurrence comparisons"] += size
    for t in factors:
        n = d*t
        if n % ell == 0:
            continue
        for m in divisors(n):
            k = n // m
            if not primitive(k, m, residues):
                assert d < n
                count["nonprimitive reductions"] += 1
                continue
            # The ell²-power kills the principal units and is the identity
            # in the residue algebra. This lifts g^k to an mth root.
            zeta = power(gs[k], modulus)
            assert power(zeta, m) == one
            assert equal_mod_ell(gs[k], zeta)
            contact = diff(gs[k], zeta)
            assert (contact == zero) == (u[n] == 0)
            count["contacts"] += 1
            count["old" if t > 1 else "new"] += 1
            count["repeated" if u[n] == 0 else "simple"] += 1
            if m == 1:
                count["m=1"] += 1
            if gcd(m, k) > 1:
                count["overlapping m,k"] += 1
            # Factor in the actual lifted algebra at all mth roots. Only
            # the zeta factor can fail to be invertible, even when split.
            product = one
            xi = one
            for i in range(1, m+1):
                xi = mul(xi, zeta)
                term = diff(gs[k], xi)
                assert unit(term) == (i != 1)
                product = mul(product, term)
            assert product == diff(gs[n], one)
            for p in primes(t):
                assert k % p == 0 and m % p != 0
                a = pow(p, -1, m) if m > 1 else 0
                target = power(zeta, a)
                assert power(target, p) == zeta
                assert equal_mod_ell(gs[k//p], target)
                assert (gs[k//p] == target) == (contact == zero)
                count["prescribed old roots"] += 1


def main():
    counts = Counter()
    for P in range(-6, 7):
        for Q in range(-5, 6):
            if not P*Q or gcd(P, Q) != 1:
                continue
            # g+1/g = P²/Q−2 is rational, so all torsion is excluded here.
            if P*P in {j*Q for j in range(1, 5)}:
                continue
            delta = P*P - 4*Q
            for ell in range(3, 60, 2):
                if len(divisors(ell)) == 2 and Q*delta % ell:
                    trial(P, Q, ell, delta, counts)
    for name in ("repeated", "m=1", "overlapping m,k", "prescribed old roots",
                 "nonreal root cases", "rational root cases", "split primes",
                 "inert primes", "new", "old"):
        assert counts[name]
    for name, value in sorted(counts.items()):
        print(f"{name:30} {value:9,d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
