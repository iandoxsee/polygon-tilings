"""Three samples of a known four-size sliding family."""

from pathlib import Path
from fractions import Fraction as F
from collections import Counter

# (left, bottom, side), modulo 7 in the horizontal direction
tiles = [(1, 3, 2), (0, 3, 1), (0, 0, 3), (4, 4, 4), (1, 5, 3), (3, 4, 1), (3, 0, 4)]
cells = Counter(
    ((x + i) % 7, y + j) for x, y, s in tiles for i in range(s) for j in range(s)
)
assert len(cells) == 56 and max(cells.values()) == 1
for x, y, s in tiles:
    assert ((x + s) % 7, y, s) not in tiles and (x, y + s, s) not in tiles
    assert {(x, y, s), ((4 - x - s) % 7, 8 - y - s, s)} == {
        t for t in tiles if t[2] == s
    }
bad = {
    (x - u) % 7
    for x, y, s in tiles
    for u, v, r in tiles
    if y + s == 8 and v == 0 and s == r
}
assert bad == {1}
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="858" height="386" viewBox="0 0 858 386"><title>A four-size sliding family</title>',
    '<rect width="858" height="386" fill="#f5f8f8"/>',
    '<g font-family="DejaVu Sans,sans-serif" fill="#153655">',
    '<text x="20" y="35" font-size="22" font-weight="bold">Slide the upper strip along the dashed line</text>',
]
for j, offset in enumerate([F(0), F(1, 3), F(2, 3)]):
    assert offset not in bad
    a = 20 + 280 * j
    svg.append(
        f'<g transform="translate({a} 55) scale(18)" stroke="#153655" stroke-width=".075">'
    )
    for k in (0, 1):
        for x, y, s in tiles:
            for h in range(-2, 3):
                left = x + 7 * h + k * offset
                u, v = max(left, 0), min(left + s, 14)
                if v <= u:
                    continue
                c = ["#153655", "#cb633c", "#ecc253", "#89c9bd"][s - 1]
                svg.append(
                    f'<rect x="{float(u):.4f}" y="{16-8*k-y-s}" width="{float(v-u):.4f}" height="{s}" fill="{c}"/>'
                )
    svg.append(
        f'<path d="M0 8H14" stroke-width=".19" stroke-dasharray=".4 .25" stroke="white"/></g><text x="{a+126}" y="372" font-size="19" text-anchor="middle">Offset {offset}</text>'
    )
Path(__file__).with_name("slide.svg").write_text("\n".join(svg + ["</g></svg>", ""]))
