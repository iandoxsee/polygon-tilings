"""Finite checks of the local comparisons in wrong-anchors.md. Python 3."""
from math import gcd, isqrt


def primes(n):
    return [p for p in range(7, n) if all(p % d for d in range(2, isqrt(p) + 1))]


def close(x, s):
    return abs(x - s) <= 10


def check_steps():
    tested = hits = complemented = 0
    for t in primes(700):
        if t < 101:
            continue
        h = t // 2
        full = (1 << h) - 1
        for k in (2, 5):
            # The bit at position x-1 records the test on |kx| mod t.
            rotated = [0]
            for i in range(1, h + 1):
                x = i * pow(k, -1, t) % t
                rotated.append(rotated[-1] ^ (1 << (min(x, t - x) - 1)))
            for d in (3, 6):
                s = t // d
                for a in range(h + 1):
                    left = rotated[a] ^ rotated[s]
                    for b in range(h + 1):
                        word = left ^ ((1 << b) - 1) ^ ((1 << s) - 1)
                        tested += 1
                        if word in (0, full):
                            hits += 1
                            complemented += word == full
                            assert (close(a, s) and close(b, s)) or (
                                k == 2 and d == 3 and min(a, h - a) < 10
                                and abs(6 * b - t) <= 18)
    return tested, hits, complemented


def check_short():
    tests = 0
    for p in primes(37):
        for q in primes(100):
            if p >= q or q % p in (1, p - 1):
                continue
            m = p * q
            for d in (3, 6):
                r = m // d
                for num, den in ((0, 1), (1, 2), (1, 9 - d)):
                    c = num * m // den
                    for offset in (-m // 100, -7, -1, 1, 7, m // 100):
                        k = c + offset
                        if k < 0 or k > m // 2:
                            continue
                        w = [j for j in range(min(c, k) + 1, max(c, k) + 1) if gcd(j, m) == 1]
                        if not w:
                            continue
                        xs = sorted(abs(den * j - num * m) for j in w)
                        top = xs[-1]
                        assert xs == [x for x in range(1, top + 1)
                                      if (top - x) % den == 0 and gcd(x, m) == 1]
                        lo, hi = sorted((k, r))
                        bound = lo if num else hi
                        for s in range(11 * bound // (10 * top) + 1, (13 * bound - 1) // (10 * top) + 1):
                            if gcd(s, m) != 1:
                                continue
                            ys = [(s * den * j) % m for j in w]
                            actual = sum(lo < min(y, m - y) <= hi for y in ys)
                            count = sum(s * x <= bound for x in xs)
                            expect = len(w) - count if num else count - sum(s * x <= k for x in xs)
                            assert actual == expect
                            tests += 1
    return tests


def check_transform():
    tested = 0
    for t in primes(90):
        h = t // 2

        def pair(e):
            return (1 << (e % t)) ^ (1 << (-e % t))

        def shift(word, e):
            i = e % t
            return ((word << i) & ((1 << t) - 1)) ^ (word >> (t - i))

        for k in (2, 5):
            for b in (1, 2, h):
                for d in (3, 6):
                    s = t // d
                    a = d // 3
                    for i in range(h + 1):
                        for j in (0, 1, i, h - i, h):
                            word = 0
                            for v in range(min(i, s) + 1, max(i, s) + 1):
                                word ^= pair(6 * b * v)
                            for v in range(min(j, s) + 1, max(j, s) + 1):
                                word ^= pair(6 * b * k * v)
                            actual = shift(word, 3 * k * b) ^ shift(word, -3 * k * b)
                            term = pair(3 * (2 * i + 1) * b) ^ pair(a * b)
                            expect = pair(3 * k * (2 * j + 1) * b) ^ pair(k * a * b)
                            for v in range(k):
                                expect ^= shift(term, 3 * (k - 1 - 2 * v) * b)
                            assert actual == expect
                            tested += 1
    return tested


if __name__ == "__main__":
    print("Step cases, constant words, complemented:", check_steps())
    print("Short counts:", check_short())
    print("Grouped transforms:", check_transform())
