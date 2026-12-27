"""Finite parts of the interface inequalities. Run with assertions enabled."""

from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")
for x, y in product(range(-7, 8), repeat=2):
    if (5 * x + 8 * y) % 7:
        continue
    z = (5 * x + 8 * y) // 7
    cost = max(0, abs(x) + abs(y) + abs(z) - 2)
    assert 7 * cost >= max(10 * x + 9 * y, 2 * x + 13 * y), (x, y, z, cost)


def bound(x, y):
    return (max(10 * x + 9 * y, 2 * x + 13 * y) + 6) // 7


for m in range(1, 11):
    # A side must contain both lengths by the boundary angle count.
    sizes = {
        (i, j)
        for i in range(1, 8 * m + 1)
        for j in range(1, 5 * m + 1)
        if 5 * i + 8 * j <= 40 * m and (40 * m - 5 * i - 8 * j) % 7 == 0
    }
    opts = {(0, 0)}
    for _ in range(3):
        opts = {(i + u, j + v) for i, j in opts for u, v in sizes}
    best = min(
        (bound(13 * m - i, 13 * m - j), i, j, (120 * m - 5 * i - 8 * j) // 7)
        for i, j in opts
    )
    print(m, 40 * m * m, 19 * m + best[0], best)
    if m == 2:
        assert 19 * m + best[0] >= 58

# Equality at 58 splits. See patches.md.
types = set()
for x, y in product(range(-7, 8), repeat=2):
    if (5 * x + 8 * y) % 7:
        continue
    z = (5 * x + 8 * y) // 7
    cost = max(0, abs(x) + abs(y) + abs(z) - 2)
    if 7 * cost == 10 * x + 9 * y and (x, y) != (0, 0):
        assert cost > 0
        types.add((x, y, z, cost))
assert types == {(1, 2, 3, 4), (3, -1, 1, 3), (4, 1, 4, 7), (7, 0, 5, 10)}
assert [r for r in types if 7 * r[3] == 2 * r[0] + 13 * r[1]] == [(1, 2, 3, 4)]
totals = []
for c, d in product(range(3), repeat=2):
    a, b = 8 - c - d, 2 - c - 2 * d
    if min(a, b) < 0:
        continue
    totals.append(5 * 9 + 9 * a + b + 16 * c + 25 * d - 1)
assert min(totals) == 118
print("At 58 splits, forced patches use at least", min(totals), "tiles.")
