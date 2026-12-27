"""Run with --four to use the four-length first-ring certificates."""

from collections import Counter, defaultdict
from heptagon import feasible, four, label, options, patterns, parse_rows


def reciprocal(i, edge):
    a, b = edge
    if (a + 1) % 7 == b:
        return a, (i, (i + 1) % 7)
    assert (b + 1) % 7 == a
    return b, ((i + 1) % 7, i)


def supported(es, others):
    allowed = set((j, p) for ee in others for j, p in enumerate(ee))
    return all(reciprocal(i, p) in allowed for i, p in enumerate(es))


def triple(es, j):
    # Traverse the central corner from the ray to j-1 to the ray to j+1.
    a, b = es[j - 1]
    c, d = es[j]
    return (
        (b, 1 if (b + 1) % 7 == a else -1),
        (j, 1),
        (c, 1 if (c - 1) % 7 == d else -1),
    )


def flip(v):
    return v[0], -v[1]


def closes(es, others, j):
    # Ordered pairs of consecutive oriented corners are the graph vertices.
    graph = defaultdict(set)
    for ee in others:
        for i in range(7):
            a, b, c = triple(ee, i)
            graph[a, b].add((b, c))
            graph[flip(c), flip(b)].add((flip(b), flip(a)))
    a, b, c = triple(es, j)
    todo = [(b, c)]
    seen = set(todo)
    for state in todo:
        for following in graph[state]:
            if following not in seen:
                seen.add(following)
                todo.append(following)
    return (a, b) in seen


def projection_rows(rows):
    family = set(rows)

    def has(*keys):
        return set(parse_rows(keys)) <= family

    return has("133", "2244", "555") and (has("046") or has("0044", "4466"))


def main():
    if not four:
        raise SystemExit("Run second.py --four")
    counts = Counter()
    for w in patterns():
        sols = list(options(w))
        for es, rs in sols:
            counts["first"] += 1
            if not supported(es, [ee for ee, rr in sols]):
                continue
            counts["reciprocal"] += 1
            # We only need necessary conditions for joint angle feasibility.
            others = [ee for ee, rr in sols if feasible(tuple(sorted(set(rs + rr))))]
            if not supported(es, others):
                continue
            counts["joint"] += 1
            assert label(w) == "AABACCD"
            if not closes(es, others, 5):
                continue
            counts["walk"] += 1
            assert projection_rows(rs)
    assert counts == {"first": 615, "reciprocal": 281, "joint": 32, "walk": 6}
    print("Two rings, four lengths", dict(counts))
    print("Every remaining system satisfies the projection lemma in second.md.")


if __name__ == "__main__":
    main()
