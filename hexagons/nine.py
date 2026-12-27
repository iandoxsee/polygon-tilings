"""Independent check of Study 02, section 2, cazzokenny/Sophie-Taeuber-Arp-Problem.
Uses z=x+y in the input, negated in check_hexagons.clip. No optimality claims.
"""
from itertools import product
from check_hexagons import clip
from witnesses import check

n = 504
hexagon = [(n,0,-n),(0,n,-n),(-n,n,0),(-n,0,n),(0,-n,n),(n,-n,0)]

def cut(poly, axis, value, sign):
    if axis == 'z':
        sign, value = -sign, -value
    return clip(poly, 'xyz'.index(axis), value, sign)

def region(**bounds):
    p = hexagon
    for axis, (lo, hi) in bounds.items():
        if lo is not None:
            p = cut(p, axis, lo, 1)
        if hi is not None:
            p = cut(p, axis, hi, -1)
    return p

fixed = [region(y=(126,None), x=(None,-259), z=(-252,None)),
         region(y=(-210,None), z=(None,-252)),
         region(y=(None,126), x=(294,None), z=(84,None))]
double = [region(y=(126,None), x=(-259,None)),
          region(y=(-210,126), x=(None,294), z=(-252,None)),
          region(y=(None,-210), z=(None,84))]
options = [[('z',280), ('x',-35)], [('x',42), ('z',0)],
           [('y',-354), ('z',-216), ('x',141)]]
orbits = set()
for cuts in product(*options):
    pieces = fixed + [cut(p, axis, c, sign) for p, (axis,c) in zip(double,cuts)
                      for sign in (-1,1)]
    xy = [[(x,y) for x,y,_ in p] for p in pieces]
    orbit, _ = check(n, xy, 9)
    orbits.add(orbit)
assert len(orbits) == 12
print('Study 02: 12 inequivalent perfect partitions at side 504, area 169344 per piece')
