"""Exercise local affine expansions and global Bonferroni bounds. Standard Python."""
from fractions import Fraction
from itertools import product
from math import comb, factorial
from random import Random


def affine_checks(rng):
    count = 0
    for p, f in [(2, 4), (3, 3), (5, 2), (7, 2)]:
        points = list(product(range(p), repeat=f))
        universe = (1 << len(points)) - 1

        def hyperplane():
            vec = rng.choice(points[1:])
            value = rng.randrange(p)
            return sum(1 << i for i, x in enumerate(points)
                       if sum(a * b for a, b in zip(x, vec)) % p == value)

        for _ in range(500):
            fiber = hyperplane() if rng.getrandbits(1) else universe
            terms = [(fiber, 1)]
            remaining = fiber
            for b in range(1, 16):
                h = hyperplane()
                remaining &= ~h
                new = []
                for x, sign in terms:
                    if x & h != x:
                        new.append((x, sign))
                        if x & h:
                            new.append((x & h, -sign))
                terms = new
                assert len(terms) <= sum(comb(b, r) for r in range(f + 1))
                for i in range(len(points)):
                    assert sum(s for x, s in terms if (x >> i) & 1) == ((remaining >> i) & 1)
                count += 1
    return count


def truncation_checks(rng):
    count = 0
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    for _ in range(1000):
        probabilities = [Fraction(rng.randrange(p), p) for p in primes]
        exact, coeff = Fraction(1), [Fraction(1)]
        for b in probabilities:
            exact *= 1 - b
            coeff.append(Fraction(0))
            for k in range(len(coeff) - 1, 0, -1):
                coeff[k] += coeff[k - 1] * b
        for k in range(1, len(probabilities), 2):
            lower = sum((-1)**j * coeff[j] for j in range(k + 1))
            assert 0 <= exact - lower <= coeff[k + 1]
            assert coeff[k + 1] * factorial(k + 1) <= sum(probabilities)**(k + 1)
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(20261230)
    print(affine_checks(rng), 'affine expansions')
    print(truncation_checks(rng), 'truncation bounds')
