"""Verify exclusions with integer weights, or regenerate with --regenerate."""

from itertools import permutations
from functools import lru_cache
from itertools import combinations
import sys
from pathlib import Path
from math import lcm
from fractions import Fraction

if not __debug__:
    raise RuntimeError("enable assertions")
four = "--four" in sys.argv
output = Path(__file__).with_name("four-weights.txt" if four else "weights.txt")
rebuild = "--regenerate" in sys.argv
if rebuild:
    from scipy.optimize import linprog

    certs = {}
else:
    certs = {
        tuple(tuple(map(int, r)) for r in row.split()[1:]): tuple(
            map(int, row.split()[0].split(","))
        )
        for row in output.read_text().splitlines()
    }


def reject(rows, weights):
    assert len(rows) == len(weights) and all(v > 0 for v in weights)
    coeff = sorted(sum(w * r.count(i) for r, w in zip(rows, weights)) for i in range(7))
    need = sum(w * (len(r) - 2) for r, w in zip(rows, weights))
    assert sum(coeff[-2:]) < need or (sum(coeff[-2:]) == need and coeff[0] != coeff[-1])


for rr, z in certs.items():
    reject(rr, z)


def canonical(w):
    def rel(v):
        return "".join(str(v.index(x)) for x in v)

    return min(rel(v[i:] + v[:i]) for v in (w, w[::-1]) for i in range(7))


def patterns():
    return sorted(
        {
            canonical(w)
            for base in (
                ("0000123", "0001123", "0011223") if four else ("0001234", "0011234")
            )
            for w in permutations(base)
        }
    )


@lru_cache(None)
def feasible(rows):
    for k in range(1, len(rows) + 1):
        if any(t in certs for t in combinations(rows, k)):
            return False
    if not rebuild:
        return True
    # Maximize a common margin, also relaxing the star rows if the system is inconsistent.
    A = [[-r.count(i) for i in range(7)] + [1] for r in rows]
    b = [2 - len(r) for r in rows]
    for i in range(7):
        for t in (-1, 1):
            A.append([t * int(j == i) for j in range(7)] + [1])
            b.append(int(t == 1))

    def solve():
        return linprog(
            [0] * 7 + [-1],
            A,
            b,
            [[1] * 7 + [0]],
            [2],
            bounds=(None, None),
            method="highs",
        )

    sol = solve()
    assert sol.success
    if -sol.fun > 1e-8:
        return True
    if abs(sol.fun) < 1e-8:
        for i in range(len(rows)):
            A[i][-1] = 0
        sol = solve()
        if sol.success and -sol.fun > 1e-8:
            return True
    assert sol.success
    terms = [
        (r, Fraction(-a).limit_denominator(100000))
        for r, a in zip(rows, sol.ineqlin.marginals)
        if a < -1e-8
    ]
    m = lcm(*(v.denominator for _, v in terms))
    rr = tuple(r for r, v in terms)
    weights = tuple(int(v * m) for r, v in terms)
    reject(rr, weights)
    certs[rr] = weights
    return False


def options(w):
    E = [[(j, (j + 1) % 7) for j in range(7) if w[j] == w[i]] for i in range(7)]
    E = [list(set(x + [t[::-1] for t in x])) for x in E]
    G = {x: [] for x in w}
    for j in range(7):
        for a, b in [(w[j - 1], w[j]), (w[j], w[j - 1])]:
            G[a].append((b, j))

    def far(e, start):
        j = e[int(not start)]
        k = e[int(start)]
        return w[j - 1] if (j + 1) % 7 == k else w[j]

    @lru_cache(None)
    def steps(i, a, b):
        src, dst = far(a, False), far(b, True)
        base = (i, a[1], b[0])
        out = set()

        def paths(x, seen, inds):
            if len(set(inds)) > 3:
                return
            if x == dst:
                out.add(tuple(sorted(inds)))
                return
            for y, j in G[x]:
                if y not in seen:
                    paths(y, seen + [y], inds + (j,))

        paths(src, [src], base)
        return sorted(out)

    def branch(es, rs):
        if len(es) == 8:
            yield tuple(es[:7]), tuple(rs)
            return
        i = len(es) % 7
        for e in E[i] if i else [es[0]]:
            for t in steps(i, es[-1], e):
                rr = tuple(sorted(set(rs + (t,))))
                if feasible(rr):
                    yield from branch(es + [e], rr)

    for e in E[0]:
        yield from branch([e], ())


def label(w):
    return "".join("ABCD"[sorted(set(w)).index(i)] for i in w)


def four_lengths():
    words = patterns()
    assert len(words) == 33
    counts = {}
    for w in words:
        sols = list(options(w))
        name = label(w)
        counts[name] = len(sols)
        if name == "AABCABD":
            assert len(sols) == 1
            _, rs = sols[0]
            assert rs == tuple(
                tuple(map(int, s))
                for s in ("056", "05666", "144", "2566", "345", "4455")
            )
            for i, keys, weights in [
                (3, ["144", "2566"], (2, 3, 2)),
                (4, ["2566"], (1, 1)),
                (5, ["05666", "144"], (6, 7, 4)),
            ]:
                reject([tuple(map(int, s)) for s in keys] + [(3, 4, 5, i, i)], weights)
        print(name, len(sols), flush=True)
    assert sum(counts.values()) == 615 and list(counts.values()).count(0) == 10
    print(len(certs), "certificates. 10 exclusions plus AABCABD by the gap argument.")
    if "--draw" in sys.argv:
        draw(counts)


def draw(counts):
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="896" height="493" viewBox="0 0 896 493"><title>Heptagons with four side lengths</title>',
        '<rect width="896" height="493" fill="#f4f7f8"/>',
        '<g font-family="DejaVu Sans,sans-serif" fill="#183450">',
        '<text x="22" y="37" font-size="25" font-weight="bold">Four lengths · 33 cyclic patterns</text>',
        '<text x="22" y="67" font-size="18">10 fail the angle test. One more fails when we fill the gap.</text>',
    ]
    for j, (word, n) in enumerate(counts.items()):
        x = 22 + 288 * (j // 11)
        y = 87 + 34 * (j % 11)
        note = "angle test" if not n else "gap test" if word == "AABCABD" else "open"
        color = {"open": "#275665", "angle test": "#a53925", "gap test": "#763779"}[
            note
        ]
        svg.append(
            f'<rect x="{x}" y="{y}" width="275" height="31" rx="4" fill="{color}" fill-opacity=".09"/>'
        )
        svg.append(
            f'<text x="{x+10}" y="{y+22}" font-family="DejaVu Sans Mono,monospace" font-size="20" letter-spacing="2">{word}</text>'
        )
        svg.append(
            f'<text x="{x+262}" y="{y+22}" text-anchor="end" font-size="17" fill="{color}">{note}</text>'
        )
    svg.append(
        '<text x="22" y="482" font-size="16">Each letter is one side length. An open pattern may still be impossible.</text></g></svg>'
    )
    Path(__file__).with_name("four.svg").write_text("\n".join(svg) + "\n")


def five_lengths():
    words = patterns()
    assert len(words) == 16
    for w in words:
        sols = list(options(w))
        print(w, len(sols), len(certs), sols[:1], flush=True)
        assert not sols


if __name__ == "__main__":
    if four:
        four_lengths()
    else:
        five_lengths()
    if rebuild:
        output.write_text(
            "".join(
                ",".join(map(str, z))
                + " "
                + " ".join("".join(map(str, r)) for r in rr)
                + "\n"
                for rr, z in sorted(certs.items())
            )
        )
