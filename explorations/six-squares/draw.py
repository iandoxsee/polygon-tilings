"""Draw actual patches of the periodic square tilings."""

from verify import TOP, ROOT, library, reduce_grid

colors = ["#153655", "#cb633c", "#ecc253", "#f8ebcb", "#89c9bd", "#327b85"]
import sys

if "--nine" in sys.argv:
    from nine import records

    TOP = 9
    colors.extend(["#675487", "#a75368", "#99b4dc"])
    patterns = records()
elif "--eight" in sys.argv:
    from survey import records

    TOP = 8
    colors.extend(["#675487", "#a75368"])
elif TOP == 7:
    colors.append("#675487")
if TOP != 9:
    patterns = records()["12345678"] if TOP == 8 else library()


def page(name, title, columns, indices):
    side = 36 if TOP == 9 else 28
    anchor = 14 if TOP == 9 else 10
    width = columns * 300 + 12
    height = 50 + 325 * ((len(indices) + columns - 1) // columns)
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}"><title>{title}</title>',
        '<rect width="100%" height="100%" fill="#f8faf9"/>',
        '<g font-family="DejaVu Sans,sans-serif" font-size="19" fill="#153655">',
        f'<text x="18" y="31" font-weight="bold">{title}</text>',
    ]
    for s, c in enumerate(colors, 1):
        x = width - (40 + 50 * TOP) + 50 * s
        svg.append(
            f'<rect x="{x}" y="15" width="17" height="17" fill="{c}" stroke="#153655"/><text x="{x+22}" y="31">{s}</text>'
        )
    for index, key in enumerate(indices):
        L, T = patterns[key - 1]
        x = 18 + 300 * (index % columns)
        y = 52 + 325 * (index // columns)
        svg.append(
            f'<svg x="{x}" y="{y}" width="276" height="276" viewBox="0 0 {side} {side}" overflow="hidden"><g stroke="#153655" stroke-width=".11">'
        )
        for s, c in enumerate(colors, 1):
            pos = {(i, j) for m, i, j in T if s == m}
            cmds = [
                f"M{max(0,i)} {min(side,side-j)}H{min(side,i+s)}V{max(0,side-j-s)}H{max(0,i)}Z"
                for i in range(1 - s, side)
                for j in range(1 - s, side)
                if reduce_grid(*L, i - anchor, j - anchor) in pos
            ]
            svg.append(f'<path fill="{c}" d="{"".join(cmds)}"/>')
        w, b, h = L
        svg.append(
            f'</g></svg><rect x="{x}" y="{y}" width="276" height="276" stroke="#153655" fill="none" stroke-width="1.5"/><text x="{x}" y="{y+26+276}" font-weight="bold">#{key:02}</text><text x="{x+276}" text-anchor="end" y="{y+26+276}">period area {w*h}</text>'
        )
    (ROOT / name).write_text("\n".join(svg + ["</g></svg>", ""]))


if TOP == 9:
    page(
        "nine.svg", "Nine square sizes  /  16 tilings up to congruence", 4, range(1, 17)
    )
elif TOP == 8:
    page(
        "eight.svg",
        "Eight square sizes  /  40 tilings up to congruence",
        4,
        range(1, 41),
    )
elif TOP == 7:
    page(
        "seven.svg",
        "Seven square sizes  /  34 tilings up to congruence",
        4,
        range(1, 35),
    )
    page("seven-sample.svg", "Seven sizes  /  Three of the 34 tilings", 3, [1, 18, 34])
else:
    page("sample.svg", "Six sizes  /  Three of the 31 tilings", 3, [1, 17, 31])
    page(
        "atlas.svg", "Six square sizes  /  31 tilings up to congruence", 4, range(1, 32)
    )

if TOP == 7:
    # Generate the six-size sample first. Keep both keys in the README image.
    sheets = [(ROOT / name).read_text() for name in ("sample.svg", "seven-sample.svg")]
    (ROOT / "compare.svg").write_text(
        '<svg xmlns="http://www.w3.org/2000/svg" width="912" height="750" viewBox="0 0 912 750">'
        "<title>Compare the six-size and seven-size tilings</title>\n"
        + sheets[0]
        + sheets[1].replace("<svg ", '<svg y="375" ', 1)
        + "</svg>\n"
    )
