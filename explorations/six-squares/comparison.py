"""Visual index for all sets of six to eight distinct sizes drawn from 1 through 8."""

from survey import ROOT, records

data = records()


def count(*missing):
    return len(data["".join(str(i) for i in range(1, 9) if i not in missing)])


out = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="900" height="520" viewBox="0 0 900 520"><title>Counting square tilings by the sizes left out</title>',
    '<rect width="900" height="520" fill="#f5f8f8"/><g font-family="DejaVu Sans,sans-serif" fill="#173854">',
    '<text x="24" y="39" font-size="24" font-weight="bold">Which sizes can we leave out?</text>',
    '<text x="24" y="72" font-size="18">Start with sizes 1 through 8. Each cell counts the tilings after two omissions.</text>',
]


def cell(x, y, n):
    color = (
        "#fed393"
        if n == 1
        else (
            "#deeeeb"
            if n < 5
            else "#a4d7cf" if n < 10 else "#347e7d" if n < 20 else "#154c5d"
        )
    )
    ink = "#173854" if n < 10 else "white"
    out.append(
        f'<rect x="{x}" y="{y}" width="53" height="38" rx="4" fill="{color}"/><text x="{x+26.5}" y="{y+26}" font-size="19" text-anchor="middle" fill="{ink}">{n}</text>'
    )


for j in range(2, 9):
    x = 64 + (j - 2) * 58
    out.append(
        f'<text x="{x+26.5}" y="113" text-anchor="middle" font-size="17" font-weight="bold">{j}</text>'
    )
    for i in range(1, j):
        y = 126 + (i - 1) * 43
        if j == i + 1:
            out.append(
                f'<text x="38" y="{y+26}" text-anchor="middle" font-size="17" font-weight="bold">{i}</text>'
            )
        cell(x, y, count(i, j))
out += [
    '<text x="24" y="473" font-size="17">Omit 1 and 2 or 1 and 3 to get a unique tiling.</text>',
    '<text x="24" y="498" font-size="17">Omit 6 and 8 to get 32 different tilings.</text>',
    '<path d="M502 103V488" stroke="#b6cdcd"/>',
    '<text x="535" y="115" font-weight="bold" font-size="20">Leave out one size</text>',
]
for j in range(1, 9):
    x = 534 + 164 * ((j - 1) // 4)
    y = 137 + 47 * ((j - 1) % 4)
    out.append(f'<text x="{x}" y="{y+25}" font-size="17">Omit {j}</text>')
    cell(x + 74, y, count(j))
out += [
    f'<text x="535" y="378" font-size="22" font-weight="bold">All eight sizes</text><text x="531" y="454" fill="#186d69" font-weight="bold" font-size="68">{count()}</text><text x="640" y="451" font-size="21">tilings</text>',
    "</g></svg>",
]
(ROOT / "comparison.svg").write_text("\n".join(out) + "\n")
