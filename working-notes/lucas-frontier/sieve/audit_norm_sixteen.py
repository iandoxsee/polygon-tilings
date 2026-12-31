"""Exact independent tests for Q=±16q, q positive odd.

This is a finite check of the predicted witness, not a proof. Python 3
standard library only. Do not use -O, which disables assertions.
Ian Doxsee used Astra 6.3 extensively.
"""
from collections import Counter
from math import gcd, isqrt, lcm, prod
from functools import lru_cache


@lru_cache(None)
def factors(n):
    """Small inputs here are parameters and indices, never Lucas terms."""
    assert n > 0
    out = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            out.append((p, e))
        p = 3 if p == 2 else p+2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def part(n):
    return prod(p for p, e in factors(n) if p % 2 and e % 2)


def good_m(m):
    if m <= 3 or m % 2 == 0:
        return False
    return part(m) == m and prod(p-1 for p, _ in factors(m)) % 4 == 0


def target(p, Q, m):
    """Return the predicted index, or None if the hypotheses do not hold."""
    q, rem = divmod(abs(Q), 16)
    disc = p*p-4*Q
    if rem or q % 2 == 0 or disc <= 0 or gcd(p, Q) != 1 or not good_m(m):
        return None
    if m % part(q) or (Q < 0 and m % part(disc)):
        return None
    # With the sign included in Q, a single test chooses the index.
    return m if (Q//16) % 4 == 1 else 2*m


def strip(a, old):
    """Primes in old disappear completely, regardless of multiplicity."""
    assert a > 0 and old > 0
    while (g := gcd(a, old)) > 1:
        a //= g
        old = g
    return a


def direct(p, Q, indices):
    """Literal recurrence. Use every earlier positive term."""
    old = p*p-4*Q
    a, b = 0, 1
    for j in range(1, max(indices)+1):
        if j in indices:
            yield j, b, strip(abs(b), old)
        old *= abs(b)
        a, b = b, p*b-Q*a


def fast(p, Q, n):
    """Compute U_n by repeated squaring of the companion matrix."""
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
    r, s = (1, 0, 0, 1), (p, -Q, 1, 0)
    while n:
        if n & 1:
            r = mul(r, s)
        s = mul(s, s)
        n //= 2
    return r[2]


def maximal(p, Q, n):
    # Strong divisibility reduces all earlier terms to those at maximal
    # proper divisors. Cross-check this shortcut in the small rectangle.
    old = (p*p-4*Q)*prod(abs(fast(p, Q, n//r)) for r, _ in factors(n))
    a = fast(p, Q, n)
    return a, strip(abs(a), old)


def small():
    counts = Counter()
    nonsquares = Counter()
    repeats = Counter()
    ms = [m for m in range(5, 130, 2) if good_m(m)]
    for p in range(-81, 82, 2):
        for sign in (-1, 1):
            for q in range(1, 80, 2):
                Q = sign*16*q
                ns = {n for m in ms if (n := target(p, Q, m)) is not None}
                if not ns:
                    continue
                for n, a, fresh in direct(p, Q, ns):
                    assert (a, fresh) == maximal(p, Q, n), (p, Q, n)
                    assert isqrt(fresh)**2 != fresh, (p, Q, n, fresh)
                    counts[sign, q % 4] += 1
                    if part(q) > 1:
                        nonsquares[sign] += 1
                    if part(q) != q:
                        repeats[sign] += 1
    assert len(counts) == 4 and len(nonsquares) == len(repeats) == 2
    print("direct + matrix checks by (sign Q, |Q/16| mod 4)", dict(counts))
    print("nonsquare q by sign", dict(nonsquares), "repeated prime in q", dict(repeats))
    return sum(counts.values())


def constructed():
    # For negative Q the extra discriminant support often takes m far
    # beyond the small rectangle. Build m first, then evaluate U_n.
    counts = Counter()
    max_case = (0,)
    for q in [1, 3, 5, 7, 9, 11, 13, 15, 25, 27, 45, 63]:
        Q = -16*q
        for p in range(1, 40, 2):
            if gcd(p, q) != 1:
                continue
            disc = p*p-4*Q
            m = lcm(part(q), part(disc))
            if not good_m(m):
                m = lcm(m, 5)
            assert good_m(m)
            assert m % part(disc) == 0
            n = target(p, Q, m)
            assert n == (m if q % 4 == 3 else 2*m)
            if m <= 129 or n > 30000:
                continue
            a, fresh = maximal(p, Q, n)
            assert a > 0 and isqrt(fresh)**2 != fresh, (p, Q, n)
            counts[q % 4] += 1
            if n > max_case[0]:
                max_case = (n, p, Q, m, disc)
    assert len(counts) == 2
    print("extra negative checks by |Q/16| mod 4", dict(counts))
    print("largest extra test (n,P,Q,m,discriminant)", max_case)
    return sum(counts.values())


def controls():
    # A repeated prime in m must not pass. Repeats in q and the
    # discriminant enter the support only through their odd exponents.
    assert not good_m(9) and not good_m(45) and not good_m(7)
    assert target(11, 16, 45) is None
    assert target(41, 16*9, 5) == 5
    assert target(11, -16*5, 5) == 10  # discriminant 441
    assert target(7, -16*5, 5) is None  # discriminant 369 = 9*41
    assert target(7, -16*5, 205) == 410
    assert target(1, -16*3, 579) == 579
    assert target(1, -16, 65) == 130
    assert target(13, 16*3, 15) is None  # negative discriminant
    assert target(15, 16*3, 15) is None  # common factor 3
    assert target(27, 32, 5) is None
    # Incorrectly granting both signs of the index gives a false result.
    # Here n=m works, while n=2m leaves only 79 squared.
    assert target(11, 16, 5) == 5
    assert list(direct(11, 16, {5, 10})) == [
        (5, 9089, 9089), (10, 623968939, 79**2)]
    # The small order m=3 cannot just be added to the domain.
    assert target(37, 48, 3) is None and maximal(37, 48, 6)[1] == 35**2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    controls()
    print("all target checks passed", small()+constructed())
