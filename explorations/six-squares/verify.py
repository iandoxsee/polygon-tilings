"""Validate and identify square tilings modulo every symmetry of the grid."""

from collections import Counter
from math import gcd
import sys, json, subprocess, tempfile
from pathlib import Path

TOP = 7 if "--seven" in sys.argv else 6
ROOT = Path(__file__).resolve().parent


def reduce_grid(W, B, H, x, y):
    t, r = divmod(y, H)
    return (x - B * t) % W, r


def parse(line, sizes=range(1, TOP + 1)):
    entries = iter(map(int, line.split()))
    cat, w, b, h = [next(entries) for _ in range(4)]
    tiles = [
        (s, j % w, j // w)
        for s in sizes
        for _ in range(next(entries))
        for j in (next(entries),)
    ]
    assert list(entries) == []
    return cat, (w, b, h), tiles


def transformed(tiles, r, f):
    for s, x, y in tiles:
        if f:
            x = -x - s
        for _ in range(r):
            x, y = -y - s, x
        yield s, x, y


def valid(G, tiles, sizes=range(1, TOP + 1)):
    w, b, h = G

    def red(x, y):
        return reduce_grid(*G, x, y)

    assert w > 0 and 0 <= b < w and h > 0
    assert all(red(x, y) == (x, y) for s, x, y in tiles)
    assert len(set(tiles)) == len(tiles)
    assert {s for s, x, y in tiles} == set(sizes)
    cells = Counter(
        red(x + i, y + j) for s, x, y in tiles for i in range(s) for j in range(s)
    )
    assert len(cells) == w * h and max(cells.values()) == 1
    for s, x, y in tiles:
        for i, j in [(s, 0), (0, s)]:
            assert (s, *red(x + i, y + j)) not in tiles


def canonical(G, tiles, sizes=range(1, TOP + 1)):
    largest = max(sizes)
    w, b, h = G

    def red(x, y):
        return reduce_grid(*G, x, y)

    ts = set(tiles)
    _, x0, y0 = next(t for t in tiles if t[0] == largest)

    def translates(x, y):
        return all((s, *red(u + x, v + y)) in ts for s, u, v in tiles)

    shifts = [
        red(u - x0, v - y0)
        for s, u, v in tiles
        if s == largest and translates(u - x0, v - y0)
    ]
    assert shifts == [(0, 0)], shifts

    out = []
    for f in range(2):
        for r in range(4):

            def vec(x, y):
                if f:
                    x = -x
                for _ in range(r):
                    x, y = -y, x
                return x, y

            (u, v), (a, c) = vec(w, 0), vec(b, h)
            H = gcd(v, c)
            W = w * h // H
            B = next(
                b0
                for b0 in range(W)
                if (u - b0 * (v // H)) % W == 0 and (a - b0 * (c // H)) % W == 0
            )
            L = W, B, H
            rot = list(transformed(tiles, r, f))
            for s, x, y in rot:
                if s != largest:
                    continue
                new = tuple((m, *reduce_grid(*L, i - x, j - y)) for m, i, j in rot)
                out.append((L, tuple(sorted(new))))
    # Check transitivity directly by mapping a base square to every other of its size.
    for s in sizes:
        base = next(i for i, t in enumerate(tiles) if t[0] == s)
        orbit = set()
        num = 0
        for f in range(2):
            for r in range(4):
                rot = list(transformed(tiles, r, f))
                vectors = list(transformed([(0, w, 0), (0, b, h)], r, f))
                if any(red(x, y) != (0, 0) for _, x, y in vectors):
                    continue
                _, x, y = rot[base]
                for m, u, v in tiles:
                    if m != s:
                        continue
                    if {(n, *red(i - x + u, j - y + v)) for n, i, j in rot} == ts:
                        orbit.add((s, u, v))
                        num += 1
        assert orbit == {t for t in tiles if t[0] == s}
    return min(out), num


def search():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "enumerate"
        subprocess.run(
            ["g++", "-O3", "-std=c++17", ROOT / "enumerate.cpp", "-o", exe], check=True
        )
        data = subprocess.check_output([exe, str(TOP)], text=True)
    counts = Counter()
    codes = set()
    for line in data.splitlines():
        scale, record = line.split(" ", 1)
        g, (w, b, h), tiles = parse(record)
        counts[scale, g] += 1
        if scale == "2":
            assert w % 2 == b % 2 == 0 and all(x % 2 == 0 for _, x, y in tiles)
            w, b = w // 2, b // 2
            tiles = [(s, x // 2, y) for s, x, y in tiles]
        else:
            assert scale == "1"
        valid((w, b, h), tiles)
        code, num = canonical((w, b, h), tiles)
        if scale == "1":
            codes.add(code)
        else:
            assert code in codes
    for scale in ("1", "2"):
        print("Scale", scale, [counts[scale, g] for g in range(8)])
    return codes


def library():
    return [
        (tuple(G), tuple(map(tuple, T)))
        for G, T in json.loads(
            (ROOT / ("tiles.json" if TOP == 6 else "seven.json")).read_text()
        )
    ]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    saved = library()
    assert len(saved) == len(set(saved)) == (31 if TOP == 6 else 34)
    orders = Counter()
    for G, T in saved:
        valid(G, T)
        key, n = canonical(G, T)
        assert key == (G, T)
        orders[n] += 1
    assert orders == {2: (19 if TOP == 6 else 22), 4: 12}
    print(len(saved), "distinct verified square tilings. Point group orders", orders)
    if "--search" in sys.argv:
        assert search() == set(saved)
