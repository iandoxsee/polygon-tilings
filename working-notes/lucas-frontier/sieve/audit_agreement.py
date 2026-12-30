"""Finite checks for agreement.md, Python 3.10+ standard library only.

The CRT and orbit tests use integer arithmetic. The Fourier identities and
Weil bound are numerical spot checks. This is not a proof of the estimates.
Ian Doxsee used Astra 6.3 extensively in this research.
"""
from cmath import exp, pi
from math import gcd, isqrt, sqrt
from itertools import product
from random import Random

assert __debug__, "Run with assertions enabled."


def prime(q):
    return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))


def crt(terms, primes):
    """Return y mod product(primes) with y + term = 0 at assigned primes."""
    y, step = 0, 1
    for k, p in enumerate(primes):
        residue = -terms[k] if k < len(terms) else 0
        y += step * ((residue - y) * pow(step, -1, p) % p)
        step *= p
    return y, step


def lifts(k, q, y):
    return -((k + y) // q), (k - y) // q


def boundary_terms(ks, q, eps, y):
    terms = []
    for k in ks:
        l, r = lifts(k, q, y)
        if l <= r:
            lo, hi = sorted((eps * l, eps * r))
            terms.extend((lo, hi + 1))
    return terms


def direct(ks, a, q, y):
    # Enumerate both symmetric lists afresh, independently of lifts().
    bit = 0
    for k in ks:
        for j in range(-k + (y + k) % q, k + 1, q):
            bit ^= int(gcd(j, a) == 1)
    return bit


def check_progressions():
    rng = Random(2106)
    cases = pairs = 0
    term_counts = set()
    for factors in ((3, 5, 7, 11), (3, 5, 7, 13), (3, 5, 7, 11, 13)):
        a = 1
        for p in factors:
            a *= p
        for eps in (-1, 1):
            q = next(s*a+eps for s in range(32, 2048, 4) if prime(s*a+eps))
            for h in (a, 3*a):
                for k2 in (0, h*q//6, h*q//3):
                    for k1 in (0, 1, q//2, q-1, q, k2, h*q//2,
                               rng.randrange(h*q//2), rng.randrange(h*q//2)):
                        ks = (k1, k2)
                        ends = sorted([0, q//2] +
                                      [min(k % q, q-1-k % q) for k in ks])
                        l, r = max(zip(ends, ends[1:]), key=lambda t: t[1]-t[0])
                        # The cell is (l,r]. Both members of a pair must fit.
                        assert 6*(r-l) >= q-1
                        assert all(lifts(k,q,l+1) == lifts(k,q,r) for k in ks)
                        terms = boundary_terms(ks, q, eps, l+1)
                        term_counts.add(len(terms))
                        root, D = crt(terms, factors[:4])
                        samples = range(l+1+(root-l-1) % D, r, D)
                        assert 6*D*(len(samples)+2) >= q-1
                        for y in samples:
                            assert all((y+v) % p == 0 for v,p in zip(terms,factors))
                            pairs += 1
                        # Compare the ends of each progression with direct counts.
                        for y in (samples[0], samples[-1], rng.randrange(l+1, r)):
                            change = sum(gcd(y+v, a) == 1 for v in terms) % 2
                            assert change == direct(ks,a,q,y) ^ direct(ks,a,q,y+1)
                        cases += 1
    assert term_counts == {0, 2, 4}
    print("Progressions:", cases, "CRT pairs:", pairs, "term counts:", sorted(term_counts))


def binary_rank(rows):
    basis = {}
    for v in rows:
        while v:
            p = v.bit_length()
            if p not in basis:
                basis[p] = v
                break
            v ^= basis[p]
    return len(basis)


def generator(q):
    return next(g for g in range(2,q) if len({pow(g,i,q) for i in range(q-1)}) == q-1)


def check_orbits():
    cases = 0
    orders = set()
    for q in (7, 11, 13, 17, 19, 23, 29, 31):
        g = generator(q)
        seq = [pow(g,i,q) for i in range(q-1)]
        n = (q-1)//2
        for a in range(3, min(q, 14), 2):
            if q % a not in (1,a-1):
                continue
            for k in range(1,a*q//2+1):
                Y = [direct((k, a*q//6),a,q,y) for y in seq]
                assert Y[:n] == Y[n:]
                if len(set(Y)) == 1:
                    continue
                f = [1-2*y for y in Y]
                shifts = [tuple(Y[i:]+Y[:i]) for i in range(n)]
                t = len(set(shifts))
                assert n % t == 0 and all((s == shifts[0]) == (i%t == 0)
                                          for i,s in enumerate(shifts))
                delta = binary_rank(sum((1-x)<<j for j,x in enumerate(s[:n]))
                                    for s in shifts)
                assert t <= (1<<delta)-1
                # Numerical check of Fourier inversion on the quotient.
                w = exp(2j*pi/t)
                coeff = [sum(f[i]*w**(-i*j) for i in range(t))/t for j in range(t)]
                m = sum(f)/(q-1)
                V = 1-m*m
                assert abs(coeff[0]-m)<1e-9 and t*V >= 2-1e-9
                assert abs(sum(abs(c)**2 for c in coeff[1:])-V)<1e-9
                assert sum(abs(c) for c in coeff[1:]) <= sqrt(t*V)+1e-9
                for i in range(t):
                    assert abs(sum(coeff[j]*w**(i*j) for j in range(t))-f[i])<1e-8
                orders.add(t)
                cases += 1
    print("Nonconstant orbit tests:", cases, "orbit sizes:", sorted(orders))


def check_characters():
    cases = 0
    max_ratio = 0.0
    for q in (7, 11, 13, 17, 19, 23, 29, 31):
        g = generator(q)
        log = {pow(g,i,q):i for i in range(q-1)}
        t = (q-1)//2
        roots = [exp(2j*pi*k/t) for k in range(t)]
        additive = [exp(2j*pi*b/q) for b in range(q)]
        # A progression of nonzero step, stopped before 0 or -1.
        prog = list(range(1, q-1, 2))
        weights = [sum(additive[-b*y % q] for y in prog)/q for b in range(q)]
        assert sum(abs(v) for v in weights) <= 1+sum(1/i for i in range(1,t+1))
        for i,j in product(range(t), repeat=2):
            if not (i or j):
                continue
            z = [0j]+[roots[(i*log[y]+j*log[y+1])%t] for y in range(1,q-1)]
            mixed = [sum(z[y]*additive[b*y % q] for y in range(1,q-1))
                     for b in range(q)]
            max_ratio = max(max_ratio, max(map(abs,mixed))/sqrt(q))
            assert max_ratio <= 2+1e-9
            assert abs(sum(weights[b]*mixed[b] for b in range(q)) -
                       sum(z[y] for y in prog)) < 1e-8
            cases += q
    print("Completed character sums:", cases,
          "largest absolute value divided by sqrt(q):", round(max_ratio, 6))


if __name__ == "__main__":
    check_progressions()
    check_orbits()
    check_characters()
