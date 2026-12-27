"""Exhaust the short words and test both directions of the contact criterion."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def runs(cells):
    rows = {}
    for x, y in cells:
        rows.setdefault(y, []).append(x)
    for xs in rows.values():
        assert len(xs) == max(xs) - min(xs) + 1
    width = max(x for x, _ in cells) - min(x for x, _ in cells) + 1
    return max(len(rows[min(rows)]), len(rows[max(rows)])) < width


count = 0
for n in range(13):
    for steps in product("RU", repeat=n):
        x = y = 0
        cells = [(x, y)]
        for step in steps:
            x += step == "R"
            y += step == "U"
            cells.append((x, y))
        assert len({(x+y) % (n+1) for x, y in cells}) == n+1
        horizontal = runs(cells)
        vertical = runs([(y, x) for x, y in cells])
        turns = sum(a != b for a, b in zip(steps, steps[1:]))
        assert (horizontal and vertical) == (turns >= 2)
        count += turns >= 2
print(f"Ribbons: {count} words with two or more turns among 8191 checked")
