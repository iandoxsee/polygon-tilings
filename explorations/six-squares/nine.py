"""Verify the nine-size catalog or replay both searches with --search."""

import argparse
from collections import Counter
import json
from math import gcd
import tempfile
from cylinders import replay, verify, read_strips, sizes
from survey import ROOT, compile_check, search, checked

KEY = "123456789"


def records():
    return [
        (tuple(g), tuple(map(tuple, t)))
        for g, t in json.loads((ROOT / "nine.json").read_text())
    ]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    verify()
    assert all(sizes(r) != tuple(map(int, KEY)) for r in read_strips())
    tilings = records()
    assert tilings == sorted(set(tilings))
    orders = Counter()
    for L, T in tilings:
        code, n = checked(KEY, L, T)
        assert code == (L, T)
        # Vertical and horizontal coordinate sets repeat with steps gcd(w,b)
        # and h, respectively. A fault must be on an integer coordinate.
        w, b, h = L
        for j, period in [(1, gcd(w, b)), (2, h)]:
            covered = {(tile[j] + k) % period for tile in T for k in range(1, tile[0])}
            assert len(covered) == period
        orders[n] += 1
    assert orders == {2: 15, 4: 1}
    print(len(tilings), "verified tilings. Point group orders", orders, flush=True)
    if args.search:
        with tempfile.TemporaryDirectory() as tmp:
            replay(tmp, 9)
            assert search(KEY, compile_check(tmp, "survey")) == set(tilings)


if __name__ == "__main__":
    main()
