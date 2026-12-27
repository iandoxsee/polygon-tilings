"""Minimum number of distinct sizes in a strip with one tile per size per period."""

from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json


def candidates(k):
    # Vertices are levels in increasing height order, edges are the squares.
    for n in range(3, (2 * k + 2) // 3 + 1):
        for graph in combinations(combinations(range(n), 2), k):
            adj = [[] for _ in range(n)]
            for i, j in graph:
                adj[i].append(j)
                adj[j].append(i)
            if any(len(a) < (2 if i in (0, n - 1) else 3) for i, a in enumerate(adj)):
                continue
            if any(min(adj[i]) >= i or max(adj[i]) <= i for i in range(1, n - 1)):
                continue
            # Harmonic heights with boundary levels fixed at 0 and 1.
            mat = [
                [
                    F(len(adj[i]) if j == i else -int(j in adj[i]))
                    for j in range(1, n - 1)
                ]
                + [F(int(n - 1 in adj[i]))]
                for i in range(1, n - 1)
            ]
            for j, row in enumerate(mat):
                assert row[j]
                row[:] = [v / row[j] for v in row]
                for i, t in enumerate(mat):
                    if j != i:
                        t[:] = [a - b * t[j] for a, b in zip(t, row)]
            y = [F(0)] + [row[-1] for row in mat] + [F(1)]
            if any(a >= b for a, b in zip(y, y[1:])):
                continue
            sizes = sorted(y[j] - y[i] for i, j in graph)
            if len(set(sizes)) != k:
                continue
            width = sum(y[j] for j in adj[0])
            if width > sizes[-1]:
                yield tuple(s / width for s in sizes)


# Each record gives W, H, then (left, bottom, side). Repeat horizontally by W.
examples = [
    (
        32,
        33,
        [
            (0, 0, 8),
            (8, 0, 9),
            (17, 0, 15),
            (0, 8, 7),
            (7, 8, 1),
            (7, 9, 10),
            (17, 15, 4),
            (21, 15, 18),
            (7, 19, 14),
        ],
    ),
    (
        33,
        32,
        [
            (0, 0, 9),
            (9, 0, 10),
            (19, 0, 14),
            (0, 9, 8),
            (8, 9, 1),
            (8, 10, 7),
            (15, 10, 4),
            (15, 14, 18),
            (0, 17, 15),
        ],
    ),
    (
        61,
        69,
        [
            (0, 0, 28),
            (28, 0, 33),
            (0, 28, 5),
            (5, 28, 7),
            (12, 28, 16),
            (28, 33, 36),
            (3, 33, 2),
            (3, 35, 9),
            (3, 44, 25),
        ],
    ),
    (
        69,
        61,
        [
            (0, 0, 33),
            (33, 0, 36),
            (0, 33, 5),
            (5, 33, 28),
            (33, 36, 25),
            (58, 36, 9),
            (67, 36, 2),
            (67, 38, 7),
            (58, 45, 16),
        ],
    ),
]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(1, 9):
        assert not list(candidates(k))
    families = set()
    more = json.loads(Path(__file__).with_name("ten.json").read_text())
    assert len(examples) == 4 and len(more) == 9
    for W, H, tiles in examples + more:
        cells = Counter(
            ((x + i) % W, y + j)
            for x, y, s in tiles
            for i in range(s)
            for j in range(s)
        )
        assert cells == Counter((x, y) for x in range(W) for y in range(H))
        sides = tuple(sorted(F(s, W) for x, y, s in tiles))
        assert (
            len(set(sides)) == len(sides) == (9 if len(families) < 4 else 10)
            and max(sides) < 1
        )
        families.add(sides)
    assert len(set().union(*families)) == 126
    assert set(candidates(9)) == {p for p in families if len(p) == 9}
    print(
        "No perfect cylinder below nine tiles. Four normalized sets at nine. Disjoint witnesses through fourteen offsets."
    )


def draw():
    W, H, tiles = examples[0]
    colors = dict(
        zip(
            sorted(s for x, y, s in tiles),
            [
                "#132c45",
                "#c14f3c",
                "#efad4e",
                "#81c8b6",
                "#e7dcbd",
                "#8471aa",
                "#4c839a",
                "#f8cf72",
                "#217d7b",
            ],
        )
    )
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="870" height="506" viewBox="0 0 870 506"><title>Two independent offsets from nine square sizes</title>',
        '<rect width="870" height="506" fill="#f5f8f8"/><g fill="#173854" font-family="DejaVu Sans,sans-serif">',
        '<text x="20" y="34" font-size="23" font-weight="bold">Nine sizes give two independent slides</text>',
        '<text x="20" y="63" font-size="17">Keep the middle strip fixed. Move the upper and lower copies separately.</text>',
    ]
    for j, (u, v, title) in enumerate(
        [
            (3, 3, "Starting offsets"),
            (13, 3, "Move the top"),
            (13, 13, "Then move the bottom"),
        ]
    ):
        offset = 20 + 284 * j
        out.append(
            f'<g transform="translate({offset} 84) scale(3.95)" stroke="#173854" stroke-width=".28">'
        )
        for row, r in enumerate([u, None, v]):
            for x, y, s in tiles:
                if r is None:
                    a = x
                    b = H - y - s
                else:
                    a = r - x - s
                    b = y
                    if (row == 0 and y + s == H) or (row == 2 and y == 0):
                        assert (2 * x + s - r) % W
                for k in range(-1, 5):
                    start = a + W * k
                    lo, hi = max(0, start), min(2 * W, start + s)
                    if lo >= hi:
                        continue
                    out.append(
                        f'<rect x="{lo}" y="{b+H*row}" width="{hi-lo}" height="{s}" fill="{colors[s]}"/>'
                    )
        out.append(
            '<path d="M0 33H64M0 66H64" stroke="white" stroke-dasharray="1.5 1" stroke-width=".85"/></g>'
        )
        out.append(
            f'<text x="{offset+126}" y="497" font-weight="bold" text-anchor="middle" font-size="17">{title}</text>'
        )
    Path(__file__).with_name("dimensions.svg").write_text(
        "\n".join(out + ["</g></svg>", ""])
    )


if __name__ == "__main__":
    import sys

    check()
    if "--draw" in sys.argv:
        draw()
