"""Exact finite sign checks for the quarter-turn descent. Python 3.9+, no packages.

All divisions in multipliers are modular. These tests check the projections on
actual full lists of embeddings, independently of the product-of-norms proof.
They do not verify the Hilbert reciprocity input or establish a general theorem.
"""
from itertools import combinations
from math import gcd, prod


def negative(j, level):
    """Sign bit of 2*cos(2*pi*j/level), evaluated by integer comparisons."""
    return int(level < 4 * (j % level) < 3 * level)


def iterate(m, b):
    """Difference the cosine bit until the last word descends to level 4m."""
    M = (1 << b) * m
    word = {i: negative(i, M) for i in range(1, M) if gcd(i, M) == 1}
    for exponent in range(b, 2, -1):
        h = 1 + (1 << (exponent - 2)) * m
        assert gcd(h, M) == 1
        word = {i: value ^ word[i*h % M] for i, value in word.items()}
    # There may be one constant change of sign over all embeddings.
    differences = {w ^ int(i % (4*m) > 2*m) ^ (i//2 % 2)
                   for i, w in word.items()}
    assert len(differences) == 1
    return word


def projection(m, b, outside):
    r = prod(outside)
    M = m << b
    L = max(8, 1 << b) * m * r
    # This lift of doubling acts trivially modulo four.
    h = next(i for i in range(1, L, 4) if i % m == 2 and gcd(i, L) == 1)
    if b >= 3:
        word = iterate(m, b)

    def mask(i):
        if b == 0:
            return negative(i, m)
        if b == 2:
            return negative(i, M) ^ negative(h*i, M)
        return word[i % M]

    # Compare a direct sum over half of the full units at L against the
    # predicted sum of quarter differences on the much smaller level m.
    Y = [i for i in range(1, L//2) if gcd(i, L) == 1 and mask(i)]
    quarter = [i for i in range(1, m//2+1) if gcd(i, m) == 1 and negative(i, m)]
    scales = [pow(prod(D), -1, m) for k in range(len(outside)+1)
              for D in combinations(outside, k)]
    count = 0
    for u in (3, 5, 7, 11, 17):
        if gcd(u, L) != 1:
            continue

        def T(x):
            return sum(i*x*u//m - i*x//m for i in quarter) % 2

        for x in range(1, 16, 2):
            # Nonunits modulo m are intentional.
            if gcd(x, r) > 1 or x % m == 0:
                continue
            actual = sum(j*x*u//L - j*x//L for j in Y) % 2
            expected = 0
            for scale in scales:
                y = x*scale % m
                if b == 0:
                    expected ^= T(y) ^ T(y*pow(2, -1, m))
                else:
                    expected ^= T(4*y) ^ T(2*y)
            assert actual == expected, (m, b, outside, u, x, actual, expected)
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    masks = 0
    for m in (3, 5, 7, 9, 11, 15, 21, 25, 27, 33):
        for b in range(3, 8):
            iterate(m, b)
            masks += 1
    comparisons = sum(projection(m, b, outside)
                      for m in (5, 7, 9, 11, 13, 15, 21, 25, 33)
                      for outside in ((), (3,), (5,), (7,), (3, 5))
                      if gcd(m, prod(outside)) == 1
                      for b in (0, 2, 3, 4, 5))
    print('Mask descents', masks)
    print('Full-field sign projections', comparisons)
