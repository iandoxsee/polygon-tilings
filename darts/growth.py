"""Deterministic extension words for rational darts. T for tip, W for wings."""
import argparse
import json
from fractions import Fraction as F
from collections import Counter
from math import isqrt, prod
from check import det, point, witness

if not __debug__:
    raise RuntimeError("Enable assertions")


def design(n):
    if n < 5 or n % 2 == 0:
        raise ValueError("Use an odd count at least 5")
    prime = [True]*(n+1)
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            for j in range(p*p, n+1, p):
                prime[j] = False
    factors = [1]*(n+1)
    for p in range(isqrt(n)+1, n+1):
        if prime[p]:
            for j in range(p, n+1, p):
                factors[j] = p
    groups = {}
    for j in range(5, n, 2):
        small, big = sorted((factors[j], factors[j+2]))
        if big > 1:
            groups.setdefault(big, []).append(small)
    selected = {1: 1}
    for p in sorted(set(factors) - {1}):
        neighbors = groups.get(p, [])
        selected[p] = p if p**len(neighbors) >= prod(selected[q] for q in neighbors)**2 else 1
    word = []
    gain = F(1)
    mult = F(1)
    for j in range(5, n, 2):
        a, b = selected[factors[j]], selected[factors[j+2]]
        wing = a > b or (a == b and j % 4 == 1)
        word.append("W" if wing else "T")
        gain *= F(max(a, b), min(a, b))
        mult *= F(j+2, j) if wing else F(j, j+2)
    if n > 25:
        assert gain**4 >= prod(max(factors[j], factors[j+2])**2 for j in range(5, n, 2))
        assert (mult * F(10, 3)).denominator >= gain
    return "".join(word)


def verify_boundary(a, pieces):
    """Check the signed interval sum on every line, including split contacts."""
    events = Counter()

    def trace(vertices, sign):
        for (x, y), (u, v) in zip(vertices, vertices[1:]+vertices[:1]):
            if x == u:
                line, start, end = ("vertical", x), y, v
            else:
                slope = F(v-y, u-x)
                line, start, end = (slope, y-slope*x), x, u
            events[line, start] += sign
            events[line, end] -= sign

    for tri in pieces:
        trace(tri, 1)
    trace([(0, 1), (1, 1), (1, 0), (a, a)], -1)
    assert not any(events.values())


def build(word, seed, geometry=False):
    y = F((4, 14)[seed], 3)
    A, B, C = (0, 1), (1, 1), (1, 0)
    pieces = list(witness(5, 1, seed+1)) if geometry else []
    for index, letter in enumerate(word):
        j = 5 + 2*index
        k = j+2
        old = 1+1/y
        assert letter in "WT"
        y = (k*y+4)/j if letter == "W" else j*y/k
        if not geometry:
            continue
        D = (old, old)
        E = (1+1/y, 1+1/y)
        if letter == "T":
            pieces.extend([(A, D, E), (C, E, D)])
        else:
            P, Q = point(A, E, F(2, k)), point(C, E, F(2, k))

            def affine(z):
                x, v = z
                return tuple(1+(1-x)*(p-1)+(1-v)*(q-1) for p, q in zip(P, Q))

            assert affine(D) == E and det(P, B, Q) < 0
            pieces = [tuple(affine(p) for p in tri) for tri in pieces]
            pieces.extend([(A, B, P), (B, C, Q)])
    a = 1+1/y
    assert a > 1 and a.denominator % 2 == 0
    if geometry:
        assert len(pieces) == 5+2*len(word)
        for u, v, w in pieces:
            assert det(u, v, w) == 2*(a-1)/len(pieces)
        verify_boundary(a, pieces)
    return a, pieces


def test():
    for n in [*range(5, 152, 2), 501, 1001, 3001]:
        word = design(n)
        a, b = [build(word, i, n <= 51 or n == 101)[0] for i in range(2)]
        assert a > b
        if n == 25:
            assert a == F(3706849589, 2440842028)
        if n == 101:
            assert all(len(str(x.numerator)) == 57 for x in (a, b))
        if n == 1001:
            assert max(len(str(x.numerator)) for x in (a, b)) == 784
    print("Nested darts: both seeds through 151 and at 501, 1001, 3001 checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, nargs="?")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    if args.count is None:
        test()
    else:
        word = design(args.count)
        params = [build(word, seed)[0] for seed in range(2)]
        if args.json:
            best = max(range(2), key=lambda i: params[i].numerator)
            a, pieces = build(word, best, True)
            print(json.dumps(dict(word=word, a=str(a), triangles=pieces), default=str))
        else:
            print(word, *params, sep="\n")
