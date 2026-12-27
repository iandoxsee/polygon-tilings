"""Verify distinct-square cylinders through side 23. Add --search for exhaustion."""

import argparse
from collections import Counter
import json
import subprocess
import tempfile
from cylinders import normalized, sizes
from survey import ROOT, compile_check


def place(W, H, R):
    sky = [0] * W

    def add(A, T):
        if not A:
            assert all(y == H for y in sky)
            yield sorted(T)
            return
        h = min(sky)
        edge = next((i for i in range(W) if sky[i] == h and sky[i - 1] > h), None)
        if edge is None:
            choices = range(W) if T else [0]
        else:
            choices = [edge]
        for s, y in A:
            if h != y:
                continue
            for x in choices:
                c = [(x + i) % W for i in range(s)]
                if all(sky[i] == y for i in c):
                    for i in c:
                        sky[i] += s
                    yield from add(A - {(s, y)}, T + [(s, x, y)])
                    for i in c:
                        sky[i] -= s

    return add(set(R), [])


def replay():
    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_check(tmp, "levels")
        lines = subprocess.check_output([exe], text=True).splitlines()
    results = set()
    for row in lines:
        w, h, *T = row.split()
        w, h = int(w), int(h)
        T = [tuple(map(int, t.split(","))) for t in T]
        results.update(normalized(w, h, r) for r in place(w, h, T))
    print(len(lines), "height assignments,", len(results), "strip types")
    return sorted(results)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    records = [
        (w, h, tuple(map(tuple, T)))
        for w, h, T in json.loads((ROOT / "levels.json").read_text())
    ]
    assert records == sorted(set(records))
    cuts = []
    for w, h, T in records:
        S = sizes((w, h, T))
        assert len(S) == len(T) and 1 <= min(S) and max(S) <= 23 and max(S) < w
        assert all(0 <= x < w and 0 <= y <= h - s for s, x, y in T)
        assert normalized(w, h, T) == (w, h, T)
        cells = Counter(
            ((x + i) % w, y + j) for s, x, y in T for i in range(s) for j in range(s)
        )
        assert len(cells) == w * h and max(cells.values()) == 1
        assert all(any(y < b < y + s for s, x, y in T) for b in range(1, h))
        cuts.append(
            any(all((p - x - 1) % w >= s - 1 for s, x, y in T) for p in range(w))
        )
    sets = set(map(sizes, records))
    shared = set.intersection(*map(set, sets))
    assert len(sets) == 4 and shared == {7, 9, 18}
    assert cuts == [True, False, True] + [False] * 5
    print(
        len(records),
        "verified strips,",
        len(sets),
        "size sets, common sizes",
        sorted(shared),
        flush=True,
    )
    if args.search:
        assert replay() == records


if __name__ == "__main__":
    main()
