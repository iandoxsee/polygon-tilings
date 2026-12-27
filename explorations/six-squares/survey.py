"""Verify all 37 lists. Use --search to rerun the enumeration, or --case 12345678."""

import argparse
from itertools import combinations
from collections import Counter
import json
import subprocess
import tempfile
from pathlib import Path
from verify import ROOT, parse, canonical, valid


def records():
    data = json.loads((ROOT / "survey.json").read_text())
    assert set(data) == {
        "".join(t) for k in (6, 7, 8) for t in combinations("12345678", k)
    }
    for key, file in [("123456", "tiles.json"), ("1234567", "seven.json")]:
        assert data[key] == json.loads((ROOT / file).read_text())
    return {
        key: [(tuple(g), tuple(map(tuple, t))) for g, t in val]
        for key, val in data.items()
    }


def checked(key, g, tiles):
    sizes = tuple(map(int, key))
    valid(g, tiles, sizes)
    return canonical(g, tiles, sizes)


def search(key, exe):
    lines = subprocess.check_output([exe, key], text=True).splitlines()
    found = set()
    counts = Counter()
    for line in lines:
        scale, rest = line.split(" ", 1)
        point, (w, b, h), tiles = parse(rest, tuple(map(int, key)))
        counts[scale] += 1
        if scale == "2":
            assert w % 2 == b % 2 == 0 and all(x % 2 == 0 for _, x, y in tiles)
            w, b = w // 2, b // 2
            tiles = [(s, x // 2, y) for s, x, y in tiles]
        else:
            assert scale == "1"
        code, _ = checked(key, (w, b, h), tiles)
        if scale == "2":
            assert code in found
        else:
            found.add(code)
    print(
        "Search",
        key,
        "integer",
        counts["1"],
        "doubled",
        counts["2"],
        "classes",
        len(found),
        flush=True,
    )
    return found


def compile_check(tmp, name):
    exe = Path(tmp) / name
    subprocess.run(
        ["g++", "-std=c++17", "-O3", ROOT / (name + ".cpp"), "-o", exe], check=True
    )
    return exe


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = records()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--case", choices=list(data))
    args = parser.parse_args()
    totals = Counter()
    for key, entries in data.items():
        assert entries == sorted(set(entries))
        counts = Counter()
        for g, tiles in entries:
            code, n = checked(key, g, tiles)
            assert code == (g, tiles)
            counts[n] += 1
        totals[len(key)] += len(entries)
        print(key, len(entries), [counts[n] for n in [1, 2, 4, 8]])
    assert totals == {6: 226, 7: 166, 8: 40}
    print("Validated 432 distinct tilings across 37 sets of sizes.", flush=True)
    if args.search or args.case:
        with tempfile.TemporaryDirectory() as tmp:
            strips = compile_check(tmp, "strips")
            trial = subprocess.run([strips], text=True, capture_output=True, check=True)
            assert trial.stderr.splitlines() == ["1234 4", "13456 14", "2468 4"]
            print("Strip candidates", trial.stderr.splitlines(), flush=True)
            exe = compile_check(tmp, "survey")
            for key in ([args.case] if args.case else data):
                assert search(key, exe) == set(data[key])


if __name__ == "__main__":
    main()
