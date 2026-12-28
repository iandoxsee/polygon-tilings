"""Compare the mode probabilities with an exact transfer by column masks."""

from math import cos, pi
from functools import lru_cache
from collections import defaultdict

assert __debug__


def modes(k, l, x):
    assert k * l % 2 == 0
    d = k // 2 if l % 2 else 0
    out = [0.0] * d + [1.0]
    for i in range(1, k // 2 + 1):
        a = cos(i * pi / (k + 1))
        for j in range(1, l // 2 + 1):
            b = cos(j * pi / (l + 1))
            p = x * x * a * a / (x * x * a * a + b * b)
            out = [z * (1 - p) + w * p for z, w in zip(out + [0, 0], [0, 0] + out)]
    return out


def counts(k, l):
    @lru_cache(None)
    def moves(used):
        if used + 1 == 1 << k:
            return [(0, 0)]
        bit = (~used) & (used + 1)
        out = [(b | bit, v) for b, v in moves(used | bit)]
        if 2 * bit < 1 << k and not used & (2 * bit):
            out.extend((b, v + 1) for b, v in moves(used | bit | (2 * bit)))
        return out

    now = {0: {0: 1}}
    for _ in range(l):
        nxt = defaultdict(lambda: defaultdict(int))
        for used, poly in now.items():
            for mask, d in moves(used):
                row = nxt[mask]
                for j, z in poly.items():
                    row[j + d] += z
        now = nxt
    return now[0]


if __name__ == "__main__":
    for k, l in [(2, 2), (4, 5), (5, 6), (6, 7), (13, 20)]:
        coeff = counts(k, l)
        print(k, l, "tilings", sum(coeff.values()))
        for a, b in [(1, 2), (1, 1), (2, 1)]:
            distr = modes(k, l, a / b)
            exact = [
                coeff.get(i, 0) * a**i * b ** (k * l // 2 - i)
                for i in range(len(distr))
            ]
            total = sum(exact)
            assert max(coeff) < len(distr)
            assert all(abs(z / total - p) < 1e-12 for z, p in zip(exact, distr))
            mean = sum(i * z for i, z in enumerate(exact)) / total
            var = sum(i * i * z for i, z in enumerate(exact)) / total - mean * mean
            print(" x", a / b, "mean %.6f variance %.6f" % (mean, var))
    print("All distributions agree within 1e-12 in each bin.")
