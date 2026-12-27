"""Check and classify the exact solutions logged by five_hexagons.py.
Run python classify_five.py five-check.txt, or pass a freshly generated log.
"""
from five_hexagons import trees, rings, polygon_data, cross, S
from itertools import combinations
from math import lcm
import sys

def change(p, k, swap):
    x, y = p
    if swap:
        x, y = y, x
    for _ in range(k):
        x, y = -y, x+y
    return x, y

def canonical(polygons, translate=False):
    # Whole boards are centered. Individual shapes may be translated.
    variants = []
    for k in range(6):
        for swap in (False, True):
            forms = []
            for poly in polygons:
                q = sorted(change(p, k, swap) for p in poly)
                a, b = q[0] if translate else (0,0)
                forms.append(tuple((x-a, y-b) for x,y in q))
            variants.append(tuple(sorted(forms)))
    return min(variants)

def sides(p):
    return list(zip(p, p[1:]+p[:1]))

def turn(a,b,c):
    return cross(a,b)+cross(b,c)+cross(c,a)

def check(board):
    for p in board:
        assert sum(cross(a,b) for a,b in sides(p)) == S.Rational(6,5)
        for a,b in sides(p):
            assert max(abs(a[0]),abs(a[1]),abs(sum(a))) <= 1
            assert a[0]==b[0] or a[1]==b[1] or sum(a)==sum(b)
            assert all(turn(a,b,c)>0 for c in p if c!=a and c!=b)
    for p,q in combinations(board,2):
        assert any(all(turn(a,b,c)<=0 for c in v)
                   for u,v in [(p,q),(q,p)] for a,b in sides(u))
    # Containment, pairwise separation and total area prove coverage.

def main(path):
    items = {str(item[0]):item for item in list(trees())+list(rings())}
    orbits = set()
    count = 0
    for line in open(path):
        if not line.startswith("('") or 'Counter' in line:
            continue
        key, values = line.strip().rsplit(' [',1)
        item = items[key]
        assert values.startswith('(') and values.endswith(')]') and '), (' not in values
        sol = dict(zip(item[-1],map(S.Rational,values[1:-2].split(', '))))
        board = polygon_data(item,sol)
        check(board)
        count += 1
        tag = canonical(board)
        if tag in orbits:
            continue
        orbits.add(tag)
        n = lcm(*(int(S.Rational(c).q) for p in board for v in p for c in v))
        shapes = {canonical([p],True) for p in board}
        print('Orbit',len(orbits),'minimum side',n,'distinct shapes',len(shapes))
        for p in board:
            print(' ',[(x*n,y*n) for x,y in p])
    assert count == 14
    print('Checked',count,'tuples in',len(orbits),'orbits.')
if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'five-check.txt')
