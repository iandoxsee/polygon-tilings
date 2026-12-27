"""Render periodic samples of the two strip catalogs from exact coordinates."""

import json
from cylinders import ROOT, read_strips, sizes, check

ink = "#153655"
palette = [
    ink,
    "#cb633c",
    "#ecc253",
    "#f8ebcb",
    "#89c9bd",
    "#327b85",
    "#675487",
    "#a75368",
    "#99b4dc",
    "#bbcf86",
    "#e499ae",
    "#6d80bf",
    "#f6a25e",
    "#309b90",
    "#bb684c",
    "#efd892",
    "#8e6b9e",
    "#327b85",
    "#e0845a",
    "#a75368",
    "#675487",
    "#bbcf86",
    "#cb633c",
]


def sheet(filename, title, entries, cols, unique):
    width = cols * 380 + 16
    height = 60 + ((len(entries) + cols - 1) // cols) * 260
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}"><title>{title}</title>',
        '<rect width="100%" height="100%" fill="#f8faf9"/>',
        f'<g font-family="DejaVu Sans,sans-serif" fill="{ink}">',
        f'<text x="20" y="33" font-size="23" font-weight="bold">{title}</text>',
    ]
    for i, (w, h, T) in enumerate(entries):
        X, Y = 20 + 380 * (i % cols), 60 + 260 * (i // cols)
        labels = ", ".join(map(str, sizes((w, h, T))))
        if unique:
            labels = labels.replace(", ", ",")
            straight = any(
                all((p - x - 1) % w >= s - 1 for s, x, y in T) for p in range(w)
            )
            sym = "straight cut" if straight else "wraps"
        else:
            sym = "half-turn" if check(w, h, T)[0] == -1 else "glide reflection"
        out.append(
            f'<text x="{X}" y="{Y+14}" font-size="{12 if len(labels) > 36 else 15 if unique else 17}" font-weight="bold">#{i+1:02}   {labels}</text>'
        )
        out.append(
            f'<text x="{X}" y="{Y+234}" font-size="16">period {w}   ·   height {h}</text>'
        )
        out.append(
            f'<text x="{X+354}" y="{Y+234}" font-size="16" text-anchor="end">{sym}</text>'
        )
        # Show as many horizontal copies as fit in the panel.
        y0 = Y + 26
        unit = min(182 / h, 354 / w)
        H = unit * h
        y0 += (182 - H) / 2
        for s, x, y in T:
            left = x - w
            while left * unit < 354:
                a = max(0, left * unit)
                b = min(354, (left + s) * unit)
                if b > a:
                    out.append(
                        f'<rect x="{X+a:.2f}" y="{y0+unit*(h-y-s):.2f}" width="{b-a:.2f}" height="{s*unit:.2f}" fill="{palette[s-1]}" stroke="{ink}" stroke-width="1"/>'
                    )
                    size = min(16, int(unit * s * 0.60))
                    if b - a >= size * 1.45 and size >= 10:
                        color = (
                            "#fff"
                            if s in {1, 6, 7, 8, 12, 14, 15, 17, 18, 20, 21}
                            else ink
                        )
                        out.append(
                            f'<text x="{X+(a+b)/2:.2f}" y="{y0+unit*(h-y-s/2)+.35*size:.2f}" font-size="{size}" fill="{color}" text-anchor="middle">{s}</text>'
                        )
                left += w
        out.append(
            f'<rect x="{X}" y="{y0:.2f}" width="354" height="{H:.2f}" fill="none" stroke="{ink}" stroke-width="2"/>'
        )
    (ROOT / filename).write_text("\n".join(out + ["</g></svg>", ""]))


if __name__ == "__main__":
    sheet(
        "cylinders.svg",
        "Sliding strips  /  All 21 types using sides up to 11",
        read_strips(),
        3,
        False,
    )
    sheet(
        "levels.svg",
        "Strips with one square of each size per period",
        json.loads((ROOT / "levels.json").read_text()),
        2,
        True,
    )
