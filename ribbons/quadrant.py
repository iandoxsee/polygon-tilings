"""Classify R^a U^c R^b in the quadrant. Tuples have order (a,b,c)."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def tile(params, code):
    """A signed arm length, followed by H or V, at a box minimum."""
    a, b, c = params
    x, y, first, axis = code
    h = abs(first)
    assert h in (a, b) and axis in ("H", "V")
    raw = {(i, 0) for i in range(h+1)}
    raw.update((h, j) for j in range(c+1))
    raw.update((i, c) for i in range(h, a+b+1))
    if first < 0:
        raw = {(i, c-j) for i, j in raw}
    if axis == "V":
        raw = {(j, i) for i, j in raw}
    return frozenset((x+i, y+j) for i, j in raw)


def possible(params, size=5):
    """Cover a corner but check overlap on entire tiles, including protrusions."""
    a, b, c = params
    target = set(product(range(size), repeat=2))
    choices = {cell: [] for cell in target}
    patterns = {tile(params, (0, 0, h, axis))
                for h in (a, -a, b, -b) for axis in ("H", "V")}
    for pattern in patterns:
        for x, y in target:
            piece = frozenset((x+i, y+j) for i, j in pattern)
            for cell in piece & target:
                choices[cell].append(piece)

    def extend(used):
        if target <= used:
            return True
        cell = min(target-used, key=lambda p: (sum(p), p))
        return any(extend(used | piece) for piece in choices[cell]
                   if used.isdisjoint(piece))

    return extend(set())


# Data for a finite corner and two infinite periodic lists.
# The code (x,y,h,axis) is explained in tile(). The last two lists repeat
# to the right and upward, respectively, including the original positions.
H, V = "H", "V"
DATA = {
    (1, 2, 2): (6, 4, [
        (0,0,2,V), (1,0,1,V), (2,0,2,H), (0,3,1,H),
        (0,4,2,V), (2,4,2,H), (5,0,1,V), (4,3,1,H)], [
        (6,0,2,H), (6,2,2,V), (9,0,1,V), (8,3,1,H)], [
        (0,7,1,H), (0,8,2,V), (2,8,2,H), (3,6,1,V)]),
    (2, 3, 1): (8, 7, [
        (0,0,3,V), (0,4,2,V), (1,0,2,V), (0,7,3,V), (2,0,3,H),
        (2,1,2,H), (3,2,2,V), (6,0,2,H), (9,0,3,H), (4,3,2,H),
        (2,6,3,V), (3,5,3,V), (5,4,3,V), (8,2,3,H), (7,3,3,H),
        (6,5,3,H), (6,6,2,H), (6,7,-3,V), (12,2,2,H), (12,6,-3,H),
        (10,4,-3,H), (12,5,-2,H)], [
        (13,0,2,H), (16,0,3,H), (15,2,3,H), (16,4,2,H),
        (19,2,2,H), (19,4,3,H), (16,6,-2,H), (19,6,-3,H)], [
        (0,11,2,V), (0,14,3,V), (4,8,-3,V), (2,10,2,V),
        (2,13,3,V), (6,11,-2,V), (4,12,-2,V), (6,14,-3,V)]),
    (2, 3, 2): (4, 4, [
        (0,0,3,V), (1,0,2,V), (2,0,3,H), (2,1,2,H)], [
        (6,0,3,H), (6,1,2,H)], [
        (0,4,3,V), (1,4,2,V)])
}


def plan(params):
    if params in DATA:
        return DATA[params]
    a, b, c = params
    assert a == c == 1
    return (2, b+3, [], [(1,0,1,H), (3,0,b,H)], [(0,0,1,V), (0,2,b,V)])


def pieces(params, end):
    w, p, corner, right, up = plan(params)
    for code in corner:
        yield tile(params, code)
    for dx, dy, row in [(p, 0, right), (0, p, up)]:
        for x, y, h, axis in row:
            for t in range(end//p+1):
                yield tile(params, (x+t*dx, y+t*dy, h, axis))


def certify(params):
    w, p, corner, right, up = plan(params)
    base = [tile(params, entry) for entry in corner+right+up]
    bound = 1+max(max(x, y) for piece in base for x, y in piece)
    assert bound >= w
    for piece in base:
        assert all(min(x, y) >= 0 and min(x, y) < w for x, y in piece)
    for code in right:
        assert max(y for x, y in tile(params, code)) < w
    for code in up:
        assert max(x for x, y in tile(params, code)) < w
    end = bound+p
    counts = Counter(cell for piece in pieces(params, end) for cell in piece
                     if max(cell) < end)
    expected = Counter((x,y) for x, y in product(range(end), repeat=2) if min(x,y) < w)
    assert counts == expected
    return bound


if __name__ == "__main__":
    count = yes = 0
    for a in range(1, 11):
        for b in range(a, a+11):
            for c in range(1, a+b+6):
                params = (a, b, c)
                match = possible(params)
                assert match == (params in DATA or a == c == 1), params
                count += 1
                yes += match
    print(f"Five-by-five corner: {count} representatives, {yes} surviving")
    for params in DATA:
        print("Periodic certificate", params, "threshold", certify(params))
    for b in range(1, 51):
        certify((1, b, 1))
    print("Infinite family samples through b=50 passed")
