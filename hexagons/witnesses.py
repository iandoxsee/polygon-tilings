"""Check 23 layouts directly from their vertices. No symbolic algebra required."""
from ast import literal_eval
from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path
from six_catalogue import key, signature

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def check(n, polygons, distinct):
    k = len(polygons)
    assert gcd(n, *(a for p in polygons for point in p for a in point)) == 1
    for poly in polygons:
        assert len(poly) == len(set(map(tuple, poly))) >= 3
        area = 0
        for (a, b), (x, y) in zip(poly, poly[1:] + poly[:1]):
            assert type(a) is int and type(b) is int
            assert max(abs(a), abs(b), abs(a+b)) <= n
            assert x == a or y == b or x+y == a+b
            area += a*y-b*x
            for u, v in poly:
                if (u, v) not in ((a, b), (x, y)):
                    assert (x-a)*(v-b) > (y-b)*(u-a)
        assert k*area == 6*n*n

    # All edge normals are among the three axial coordinate functionals.
    def projections(p):
        for coords in zip(*[(x, y, x+y) for x, y in p]):
            yield min(coords), max(coords)

    for p, q in combinations(polygons, 2):
        assert any(b <= c or d <= a for (a, b), (c, d) in
                   zip(projections(p), projections(q)))
    shapes = list(map(signature, polygons))
    assert len(set(shapes)) == distinct <= k
    return (n, key(polygons)), shapes


seen = set()
summary = Counter()
lines = (HERE/"five-layouts.txt").read_text().splitlines()
for start in range(0, 30, 6):
    parts = lines[start].split()
    n, distinct = int(parts[4]), int(parts[-1])
    polygons = [literal_eval(line.strip()) for line in lines[start+1:start+6]]
    orbit, _ = check(n, polygons, distinct)
    seen.add(orbit)
    summary[n, distinct] += 1
assert len(seen) == 5 and summary == {(35, 3): 1, (1120, 4): 4}
six = json.loads((HERE/"six-layouts.json").read_text())
summary.clear()
for entry in six:
    n, labels = entry["side"], entry["shapes"]
    assert len(entry["polygons"]) == len(labels) == 6
    orbit, shapes = check(n, entry["polygons"], len(set(labels)))
    for i, j in combinations(range(6), 2):
        assert (shapes[i] == shapes[j]) == (labels[i] == labels[j])
    seen.add(orbit)
    summary[n, len(set(labels))] += 1
assert len(six) == 18 and len(seen) == 23
assert summary == {(1, 1): 1, (2, 1): 3, (2, 2): 10, (12, 3): 1,
                   (24, 3): 1, (24, 5): 2}
print("Hexagons: five 5-piece and eighteen 6-piece layouts verified")
