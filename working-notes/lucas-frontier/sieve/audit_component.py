"""Exact binary checks for one-character.md and fourth-full.md.
Run with Python 3.10 or later, without external packages.
These check detection and finite averages only. They do not verify field
arithmetic, height estimates, or any asymptotic assertion.
"""
from math import isqrt


def detection(q):
    """All variable cutoffs against the one-third reference, modulo two."""
    d, ref = q // 2, q // 3
    # The bit at r-1 records the overlap after multiplication by r.
    rows = []
    for i in range(1, d+1):
        rows.append(sum(1 << (r-1) for r in range(1, d+1)
                        if q < 3*((i*r) % q) < 2*q))
    # On a group of odd order, a nonconstant overlap here cannot
    # be fixed by multiplication by 3.  Check both statements directly.
    triple = [min(3*r % q, -3*r % q)-1 for r in range(1, d+1)]
    v = 0
    for row in rows[:ref]:
        v ^= row
    for k in range(d+1):
        assert (v in (0, (1 << d)-1)) == (k == ref)
        if k != ref:
            assert any(((v >> i) ^ (v >> j)) & 1
                       for i, j in enumerate(triple))
        if k < d:
            v ^= rows[k]
    return d


def multiplicative_cycle(r):
    """Find a primitive binary polynomial by walking the whole cycle."""
    n = 1 << r
    for p in range(n+1, 2*n, 2):
        x, cycle = 1, []
        for _ in range(n-1):
            cycle.append(x)
            x <<= 1
            if x >= n:
                x ^= p
            if x == 1:
                break
        if len(cycle) == n-1:
            assert sorted(cycle) == list(range(1, n))
            return cycle
    raise AssertionError(r)


def check_orbits(r, b, cycle):
    n = 1 << r
    u = (n-1)//b
    # Restrict the full scalar group to its order-b subgroup.  Regard
    # the nonzero field elements as coefficient vectors of binary forms.
    orbits = [cycle[i::u] for i in range(u)]
    scores = [[sum(1-2*((x & y).bit_count() % 2) for y in orbit)
               for x in range(n)] for orbit in orbits]
    for row in scores:
        weights = [(b-s)//2 for s in row]
        assert weights[0] == 0 and all(w % 2 == 0 for w in weights)
        assert 2*sum(weights) == n*b
        assert sum((2*w-b)**2 for w in weights) == n*b
        assert any(b <= 4*w and 3*w <= 2*b for w in weights[1:])
        if b % 3:
            assert any(2*b <= 13*w and 7*w <= 4*b for w in weights[1:])
        if u == 1:
            assert row[1:] == [-1]*(n-1)
    # Rational model weights on one, two, or three separate orbits.
    # M(x) = totals[x]/(b*S).  Clear denominators before comparing.
    for count in range(1, min(u, 3)+1):
        coeff = list(range(1, count+1))
        S = sum(coeff)
        totals = [sum(a*y for a, y in zip(coeff, values))
                  for values in zip(*scores[:count])]
        assert totals[0] == b*S
        assert sum(y*y for y in totals) == n*b*sum(a*a for a in coeff)
        peak = max(map(abs, totals[1:]))
        assert peak*(n-1) >= b*S
        if u > 2*count:
            assert 2*count*peak**2 >= b*S**2
        else:
            assert 2*count*peak >= S


def main():
    primes = [q for q in range(7, 1000, 4)
              if all(q % i for i in range(2, isqrt(q)+1))]
    print("Odd-degree primes and unequal cutoffs checked:",
          len(primes), sum(map(detection, primes)))
    checks = 0
    for r in range(2, 11):
        cycle = multiplicative_cycle(r)
        for b in range(3, 1 << r, 2):
            if len(cycle) % b == 0 and all(pow(2, j, b) != 1 for j in range(1, r)):
                check_orbits(r, b, cycle)
                checks += 1
    print("Simple component models checked:", checks)


if __name__ == "__main__":
    main()
