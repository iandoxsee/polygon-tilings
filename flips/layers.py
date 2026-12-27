"""Construct all layer words. Independently count pure tilings by edge growth."""
from itertools import combinations
from math import comb
from tiles import (U, V, D, add, sub, mul, sides, canonical, quad,
                   boundary, cycle, legal, directions, kind, Counter)
from frozen import twist


def layer(p, q, first):
    """Outside ring. p,q are counts in the frame of the first family."""
    A, B = (U, V) if first == "U" else (V, U[1:]+U[:1])
    for i in range(6):
        a, b = A[i], A[(i+1) % 6]
        normal = B[i]
        # The 2p-1 triangles next to a length-p edge.
        def pt(j, k):
            return add(add(mul(a, j), mul(b, k)), mul(normal, q))
        for k in range(p):
            u = pt(p-1-k, k)
            yield canonical(u, add(u, a), add(u, b))
            if k:
                yield canonical(u, add(u, a), pt(p-k, k-1))
        # The q squares spanning the preceding edge of the other family.
        step = sub(B[i], B[i-1])
        for k in range(q):
            u = add(add(mul(a, p-1), mul(B[i-1], q)), mul(step, k))
            yield quad(u, add(u, step), a)


def pure(word):
    p, q = word.count("U"), word.count("V")
    tiles = set()
    for letter in word:
        if letter == "U":
            tiles.update(layer(p, q, "U"))
            p -= 1
        else:
            tiles.update(layer(q, p, "V"))
            q -= 1
    return frozenset(tiles)


def turn_back(state):
    def vertex(point):
        a, b, c, d = point
        return a, b, -d, c+d
    return frozenset(canonical(*(vertex(v) for v in t)) for t in state)


def border(p, q):
    out = []
    for i in range(6):
        start = add(mul(U[i], p), mul(V[i-1], q))
        mid = add(mul(U[i], p), mul(V[i], q))
        out.extend(add(start, mul(sub(V[i], V[i-1]), j)) for j in range(q))
        out.extend(add(mid, mul(sub(U[(i+1) % 6], U[i]), j)) for j in range(p))
    return tuple(out)


def wedge(start, stop):
    return sum(1 << ((start+k) % 12) for k in range((stop-start) % 12))


def enumerate_pure(p, q):
    """Try a square and a triangle at exposed edges. No layer constraint."""
    board = border(p, q)
    ds = directions(board)
    all_angles = (1 << 12)-1
    free = {x: wedge(ds[i], ds[i-1]+6) for i, x in enumerate(board)}
    vector = {d: v for v, d in D.items()}

    def grow(edges, tri, sq):
        if not edges:
            assert tri == sq == 0
            return 1
        x, y = min(edges, key=lambda e: (free[e[0]].bit_count(), e))
        delta = sub(y, x)
        d = D[delta]
        count = 0
        for square in (False, True):
            if (square and not sq) or (not square and not tri):
                continue
            z = vector[(d+(3 if square else 2)) % 12]
            t = (x,y,add(y,z),add(x,z)) if square else (x,y,add(x,z))
            turns = directions(t)
            changes = {}
            for i, v in enumerate(t):
                want = wedge(turns[i], turns[i-1]+6)
                available = free.get(v, all_angles)
                rest = available ^ want
                if (available & want) != want:
                    break
                # A remaining 30 degree sector alone cannot be filled.
                if any(rest & (1 << k) and not rest & ((1 << ((k-1)%12)) |
                       (1 << ((k+1)%12))) for k in range(12)):
                    break
                changes[v] = rest
            else:
                updated = edges.copy()
                for a, b in sides(t):
                    if (a,b) in updated:
                        updated.remove((a,b))
                    else:
                        assert (b,a) not in updated
                        updated.add((b,a))
                saved = {v: free.get(v, all_angles) for v in t}
                free.update(changes)
                count += grow(updated, tri-(not square), sq-square)
                free.update(saved)
        return count

    return grow(set(sides(board)), 6*(p*p+q*q), 6*p*q)


def verify(p, q):
    seen = set()
    for positions in combinations(range(p+q), p):
        word = "".join("U" if j in positions else "V" for j in range(p+q))
        state = pure(word)
        assert Counter(map(kind, state)) == Counter(U=6*p*p, V=6*q*q, S=6*p*q)
        assert boundary(state) == set(sides(border(p,q)))
        frozen = turn_back(state)
        assert twist(frozen) == state and not list(legal(frozen))
        assert all(kind(tile) != "S" for tile in frozen)
        seen.add(frozen)
    assert len(seen) == comb(p+q,p)
    assert len({cycle(s, False) for s in seen}) == 1
    return len(seen)


if __name__ == "__main__":
    for p, q in [(1,1), (1,2), (2,2), (2,3), (3,3), (3,4), (4,4)]:
        count = verify(p,q)
        assert enumerate_pure(p,q) == count
        print(f"Layers ({p},{q}): {count} isolated states, direct count agrees")
