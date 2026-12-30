"""Finite part of faithful-lift.md. Python 3, standard library, assertions on."""
from collections import Counter
from math import isqrt

assert __debug__


def threshold(t):
    """Determinant threshold for t distinct primes in the odd part of r-1."""
    length = 2**t
    return (4*(length-1))**(length//2)//2 if t else 0


def sieve(bound):
    """Return all rational primes up to and including bound."""
    bits = bytearray([1]) * (bound+1)
    for p in range(2, isqrt(bound)+1):
        if bits[p]:
            for x in range(p*p, bound+1, p):
                bits[x] = 0
    return [p for p in range(2, bound+1) if bits[p]]


def distinct_primes(n, primes):
    factors = []
    for v in primes:
        if v*v > n:
            break
        if n % v == 0:
            factors.append(v)
            while n % v == 0:
                n //= v
    if n > 1:
        factors.append(n)
    return factors


def check(r, M, factors):
    """Evaluate the mixed difference at individual residues, without full tables."""
    h = r*M
    phi = (r-1)*M
    terms = [1]
    for v in factors + [r]:
        if v == r:
            shift = 1 + M
        else:
            shift = 1
            for g in range(2, r):
                shift = pow(g, phi//v, h)
                if shift != 1:
                    break
        assert shift != 1 and pow(shift, v, h) == 1
        terms += [w*shift % h for w in terms]
    assert len(set(terms)) == 2**(len(factors)+1)
    for j in range(min(M, 100)):
        x = 1+r*j  # unit modulo r
        parity = sum((x*w % h) > h//2 for w in terms) % 2
        if parity:
            return j
    raise AssertionError((r, M, factors))


if __name__ == '__main__':
    primes = sieve(threshold(3))
    counts = Counter()
    maximum = 0
    for r in primes:
        if r == 2:
            continue
        factors = [v for v in distinct_primes(r-1, primes) if v != 2]
        t = len(factors)
        if t > 3:
            continue
        M = r
        while M <= threshold(t):
            j = check(r, M, factors)
            maximum = max(maximum, j)
            counts[t] += 1
            M *= r
    for t in range(4):
        print('t, threshold, checks', t, threshold(t), counts[t])
    print('total and largest j', sum(counts.values()), maximum)
    assert counts == {2: 5, 3: 9567} and maximum == 13
    old = [x for x in range(1, 3721) if pow(x, 60, 3721) == 1]
    new = [x for x in old if pow(x, 4, 3721) == 1]
    assert len(old) == 60 and new == [1, 682, 3039, 3720]
    assert 601 in primes and 601 in old and 601 not in new
