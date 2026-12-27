"""Rebuild the diagrams for darts, ribbons, layers and Mondrian partitions."""
from pathlib import Path
from darts.check import witness, parameter, point
from mondrian.check import layout, verify
from fractions import Fraction as F

ROOT = Path(__file__).resolve().parent
INK = "#16354b"
TEAL, GOLD, RED = "#90d7c6", "#ffd389", "#bb3531"


class Diagram:
    def __init__(self, width, height, title):
        self.lines = [
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
            f'font-family="DejaVu Sans,sans-serif" fill="{INK}" text-anchor="middle">',
            f"<title>{title}</title>",
            '<rect width="100%" height="100%" fill="#fff"/>',
        ]

    def label(self, x, y, text, size=17, color=INK, weight=500):
        self.lines.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
                          f'fill="{color}">{text}</text>')

    def poly(self, pts, fill, stroke=INK, width=1.8):
        coords = " ".join(f"{float(x):.3f},{float(y):.3f}" for x, y in pts)
        self.lines.append(f'<polygon points="{coords}" fill="{fill}" stroke="{stroke}" '
                          f'stroke-width="{width}" stroke-linejoin="round"/>')

    def box(self, x, y, w, h, fill):
        self.poly([(x, y), (x+w, y), (x+w, y+h), (x, y+h)], fill)

    def save(self, file):
        (ROOT / file).write_text("\n".join(self.lines + ["</svg>", ""]), encoding="utf8")


def darts():
    pic = Diagram(770, 406, "Seven equal areas in D(41/26)")
    a = parameter(7, 1, 2)
    A, B, C, D = (0, 1), (1, 1), (1, 0), (a, a)
    P, Q = point(C, D, F(2, 7)), point(A, D, F(4, 7))

    def xy(p):
        return 39+210*float(p[0]), 366-210*float(p[1])

    colors = [GOLD, TEAL, "#b5e6dc", "#bdd7fb", "#91bff4", "#bdd7fb", "#91bff4"]
    for triangle, color in zip(witness(7, 1, 2), colors):
        pic.poly([xy(p) for p in triangle], color)
    pic.poly([xy(P), xy(Q)], "none", RED, 3)
    for name, p, dx, dy in [("A", A, -14, 6), ("B", B, -14, 23), ("C", C, 0, 24),
                            ("D", D, 16, 4), ("P", P, 16, 7), ("Q", Q, -4, -10)]:
        x, y = xy(p)
        pic.label(x+dx, y+dy, name, 17, INK, 700)
    pic.label(570, 78, "D(41/26)", 27, INK, 700)
    pic.label(570, 109, "Each triangle has area 15/182")
    for j, line in enumerate(["1 part in BCP", "2 parts in BAQ", "4 parts in PDQ"]):
        pic.box(467, 155+j*49, 22, 22, colors[[0, 1, 3][j]])
        pic.label(586, 173+j*49, line)
    pic.label(570, 342, "P, B and Q lie on one line", 17, RED, 600)
    pic.save("darts/seven.svg")


def ribbons():
    pic = Diagram(770, 295, "Two bottom contacts pointing inward")
    pic.label(180, 39, "A two-bend ribbon", 20, INK, 700)
    pic.label(550, 39, "The forced collision", 20, INK, 700)
    for i, j in [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (4, 2), (5, 2)]:
        pic.box(54+42*i, 170-42*j, 42, 42, TEAL)
    pic.label(180, 261, "Three right, two up, two right", 16)
    for i, j in [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 3)]:
        pic.box(442+36*i, 176-36*j, 36, 36, TEAL)
    for i, j in [(3, 0), (4, 0), (5, 0), (3, 1), (3, 2)]:
        pic.box(442+36*i, 176-36*j, 36, 36, GOLD)
    pic.box(514, 104, 36, 36, RED)
    pic.label(532, 131, "×", 26, "white", 700)
    pic.label(496, 202, "⟶", 29)
    pic.label(604, 202, "⟵", 29)
    pic.label(550, 261, "The lower arm hits the filled column", 16)
    pic.save("ribbons/contact.svg")


def mondrian():
    W, H, boxes = layout(1, 2, 170, 39)
    verify(W, H, boxes, 8)
    pic = Diagram(800, 385, "Seven noncongruent rectangles with defect 8")
    pic.label(400, 40, "1,638 × 585", 23, INK, 700)
    for (x, y, u, v), color in zip(boxes, [TEAL, GOLD, GOLD, TEAL, "#e5ecf3",
                                         "#b5cefb", "#b5cefb"]):
        left, top = 31+y*.45, 65+x*.45
        w, h = .45*(v-y), .45*(u-x)
        pic.box(left, top, w, h, color)
        pic.label(left+w/2, top+h/2+5, f"{v-y} × {u-x}", 15, INK, 600)
    pic.label(400, 363, "Smallest area 136,887     ·     Largest area 136,895", 17)
    pic.save("mondrian/seven.svg")


def layers():
    from itertools import combinations
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).parent/"flips"))
    from layers import pure, turn_back
    from tiles import kind, xy
    pic = Diagram(960, 680, "All six states of the doubled frozen board")
    for j, pos in enumerate(combinations(range(4), 2)):
        word = "".join("U" if i in pos else "V" for i in range(4))
        cx, cy = 160+320*(j%3), 153+335*(j//3)
        for tile in sorted(turn_back(pure(word))):
            pts = [(cx+36*x, cy-36*y) for x, y in map(xy, tile)]
            pic.poly(pts, {"U":TEAL, "V":GOLD, "R":"#dae5f4"}[kind(tile)], width=1.2)
        pic.label(cx, cy+171, word, 20, INK, 700)
    pic.save("flips/layers.svg")


def bends():
    from ribbons.quadrant import DATA, pieces
    pic = Diagram(1050, 430, "Periodic tilings of three bent strips")
    palette = [TEAL, GOLD, "#adc8ee", "#f4a89a", "#cfb8df", "#d2e191"]
    for col, params in enumerate(DATA):
        w, p = DATA[params][:2]
        count = w + 2*p
        unit, left = 308/count, 20+350*col
        pic.label(left+154, 37, str(params), 23, INK, 700)
        colored = {}
        for tile in pieces(params, count):
            cells = {(x,y) for x,y in tile if max(x,y)<count}
            if not cells:
                continue
            neighbors = {colored.get((x+dx,y+dy)) for x,y in cells
                         for dx,dy in [(1,0),(-1,0),(0,1),(0,-1)]}
            shade = next(shade for shade in palette if shade not in neighbors)
            for x,y in sorted(cells):
                colored[x,y] = shade
                xx, yy = left+x*unit, 365-(y+1)*unit
                pic.poly([(xx,yy),(xx+unit,yy),(xx+unit,yy+unit),(xx,yy+unit)],
                         shade, "#ffffff", 0.8)
        pic.label(left+154, 405, f"Width {w}   ·   Period {p}", 18)
    pic.save("ribbons/bends.svg")


def nested():
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).parent/"darts"))
    from growth import build
    pic = Diagram(1040, 378, "Two extensions of the same five-triangle dart")
    for j, (step, title) in enumerate([("", "Seed"), ("T", "Extend the tip"),
                                       ("W", "Add both wings")]):
        a, pieces = build(step, 0, True)
        side = 268 / float(a)
        cx = 175+345*j
        for i, tile in enumerate(pieces):
            pts = [(cx-134+side*float(x), 324-side*float(y)) for x,y in tile]
            fill = [TEAL, GOLD, "#aac8ef", "#dce9f8", "#aac8ef", "#ea917a", "#ea917a"][i]
            pic.poly(pts, fill, INK, 1.6)
        pic.label(cx, 35, title, 22, INK, 700)
        pic.label(cx, 357, f"{len(pieces)} triangles   ·   a = {a}", 18)
    pic.save("darts/nested.svg")


if __name__ == "__main__":
    ribbons()
    darts()
    mondrian()
    layers()
    bends()
    nested()
