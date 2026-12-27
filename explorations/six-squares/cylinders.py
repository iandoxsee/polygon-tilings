"""Check normalized strip certificates and optionally rerun the cylinder search."""

from collections import Counter
from itertools import combinations, product
import argparse
import json
import subprocess
import tempfile
from survey import ROOT, compile_check

LIMIT = 11


def read_strips():
    return [
        (w, h, tuple(map(tuple, T)))
        for w, h, T in json.loads((ROOT / "cylinders.json").read_text())
    ]


def sizes(record):
    return tuple(sorted({s for s, x, y in record[2]}))


def images(w, h, T):
    # Sign changes and all horizontal translations preserve this cylinder.
    for f, g, a in product((1, -1), (1, -1), range(w)):
        U = tuple(
            sorted(
                (s, (f * x + a - (s if f < 0 else 0)) % w, y if g > 0 else h - y - s)
                for s, x, y in T
            )
        )
        yield (f, g, a), U


def normalized(w, h, T):
    return w, h, min(U for _, U in images(w, h, T))


def check(w, h, T):
    S = sizes((w, h, T))
    assert min(S) > 0 and max(S) <= LIMIT and max(S) < w
    assert all(0 <= x < w and 0 <= y <= h - s for s, x, y in T)
    assert normalized(w, h, T) == (w, h, T)
    # Verify coverage and no equal full contacts, including across the cut.
    cells = Counter(
        ((x + i) % w, y + j) for s, x, y in T for i in range(s) for j in range(s)
    )
    assert len(cells) == w * h and max(cells.values()) == 1
    for s, x, y in T:
        assert (s, (x + s) % w, y) not in T and (s, x, y + s) not in T
    # Every internal level is crossed. The two stabilizers on the cylinder
    # must be transitive on the squares of each size.
    assert all(any(y < b < y + s for s, x, y in T) for b in range(1, h))
    stabilizers = [m for m, U in images(w, h, T) if U == T]
    assert len(stabilizers) == 2 and stabilizers[0] == (1, 1, 0)
    f, g, a = stabilizers[1]
    assert g == -1
    assert f == -1 or 2 * a == w
    for s, x, y in T:
        image = (s, (f * x + a - (s if f < 0 else 0)) % w, h - y - s)
        assert {(s, x, y), image} == {t for t in T if t[0] == s}
    return (f, a)


def group(lines):
    rooted = Counter()
    classes = set()
    for row in lines:
        w, h, *triples = row.split()
        record = normalized(
            int(w), int(h), [tuple(map(int, t.split(","))) for t in triples]
        )
        rooted[sizes(record)] += 1
        classes.add(record)
    return rooted, sorted(classes, key=lambda rec: (sizes(rec), rec))


def replay(tmp, limit):
    exe = compile_check(tmp, "strips")
    trial = subprocess.run(
        [exe, str(limit)], text=True, capture_output=True, check=True
    )
    rooted, found = group(trial.stdout.splitlines())
    assert found == [r for r in read_strips() if max(sizes(r)) <= limit]
    for S in sorted(rooted):
        print(
            S,
            "rooted",
            rooted[S],
            "distinct",
            sum(sizes(r) == S for r in found),
            flush=True,
        )


def verify():
    records = read_strips()
    kinds = Counter(check(*rec)[0] for rec in records)
    assert len(set(records)) == len(records)
    sets = set(map(sizes, records))
    assert len(sets) == 13 and kinds == {-1: 17, 1: 4}
    assert all(set(S) & set(T) for S, T in combinations(sets, 2))
    print(
        len(sets),
        "size sets,",
        len(records),
        "strips,",
        kinds[-1],
        "half-turns,",
        kinds[1],
        "glide reflections",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    verify()
    if args.search:
        with tempfile.TemporaryDirectory() as tmp:
            replay(tmp, LIMIT)
