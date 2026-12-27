"""Enumerate the level graphs and check the two Pell families."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")


def graph_list():
    for n in range(2, 7):
        for edges in combinations(combinations(range(n), 2), 7):
            if not all(any(b == i for a, b in edges) for i in range(1, n)):
                continue
            if not all(any(a == i for a, b in edges) for i in range(n-1)):
                continue
            if not all(sum(i in e for e in edges) >= 3 for i in range(1, n-1)):
                continue
            reverse = tuple(sorted((n-1-b, n-1-a) for a, b in edges))
            yield edges, min(edges, reverse)


def layout(g, h, l, t):
    p, q, r, s = g*l, g*t, h*l, h*t
    assert 4*t < l < 5*t and (s+r) % 2 == 0
    W, H = 15*q, 21*s
    a, b, c = 7*q-p, 6*q, 7*q+p
    d, e, f = 8*s-r, 13*s-r, 3*(7*s+r)//2
    boxes = [(a, 0, W, d), (0, 0, a, f), (0, f, c, H), (c, e, W, H),
             (b, d, W, e), (a, d, b, f), (b, e, c, f)]
    return W, H, boxes


def verify(W, H, boxes, defect):
    sizes = set()
    areas = []
    for x, y, u, v in boxes:
        assert 0 <= x < u <= W and 0 <= y < v <= H
        sizes.add(tuple(sorted((u-x, v-y))))
        areas.append((u-x)*(v-y))
    assert len(sizes) == len(boxes) == 7
    assert sum(areas) == W*H and max(areas)-min(areas) == defect
    for (x, y, u, v), (a, b, c, d) in combinations(boxes, 2):
        assert u <= a or v <= b or c <= x or d <= y


if __name__ == "__main__":
    graphs = list(graph_list())
    reps = sorted(set(rep for _, rep in graphs))
    assert len(graphs) == 12 and len(reps) == 7
    for rep in reps:
        print(" ".join(f"{a}{b}" for a, b in rep))
    for g, h, l, t, D in [(7, 5, 13, 3, 280), (1, 2, 170, 39, 8)]:
        for step in range(20):
            assert 4*g*h*abs(l*l-19*t*t) == D
            verify(*layout(g, h, l, t), D)
            l, t = 170*l+741*t, 39*l+170*t
    print("Mondrian: 12 graphs, 7 up to reversal and 40 partitions checked")
