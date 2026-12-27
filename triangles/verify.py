"""Check a JSON witness by direct integer geometry, independent of its generator."""
import sys,json
from itertools import combinations
if not __debug__:raise RuntimeError('Assertions required')
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def oriented_boundaries(tiles,bounds):
    """Match the net directed interval multiplicity on every line.

    One family at a time keeps peak memory low on large integer witnesses.
    A segment from u to v contributes a start at u and an end at v
    even if v<u. On a fixed line these differences, starting from
    multiplicity zero at minus infinity, determine the directed sum.
    """
    (a,b),(c,d),(e,f)=bounds
    for axis in range(3):
        events={}
        def segment(line,u,v):
            for x,sign in ((u,1),(v,-1)):
                key=line,x
                value=events.get(key,0)+sign
                if value:events[key]=value
                else:events.pop(key,None)
        # Tiles are traversed counterclockwise for either sign of s.
        # Subtract the board by traversing its boundary clockwise.
        if axis==0:  # x fixed, intervals parametrized by y
            for x,y,s in tiles:segment(x,y+s,y)
            segment(a,max(c,e-a),min(d,f-a))
            segment(b,min(d,f-b),max(c,e-b))
        if axis==1:  # y fixed, parametrized by x
            for x,y,s in tiles:segment(y,x,x+s)
            segment(c,min(b,f-c),max(a,e-c))
            segment(d,max(a,e-d),min(b,f-d))
        if axis==2:  # x+y fixed, parametrized by x
            for x,y,s in tiles:segment(x+y+s,x+s,x)
            segment(e,min(b,e-c),max(a,e-d))
            segment(f,max(a,f-d),min(b,f-c))
        assert not events,'Oriented boundaries do not match'

def check(data):
    shape,n=data['shape'],data['order']
    bounds=data['bounds']
    (a,b),(c,d),(e,f)=bounds
    assert all(type(v) is int for t in bounds for v in t)
    assert a<b and c<d and a+c<=e<f<=b+d
    # The board is the intersection of three strips, x, y and x+y.
    # Determine all vertices by intersecting pairs of bounding lines.
    corners={(x,y) for x in (a,b) for y in (c,d) if e<=x+y<=f}
    corners.update((x,z-x) for x in (a,b) for z in (e,f) if c<=z-x<=d)
    corners.update((z-y,y) for y in (c,d) for z in (e,f) if a<=z-y<=b)
    sides=[sum(p==u for p in [point[k] if k<2 else sum(point) for point in corners])>=2
           for k,t in enumerate(bounds) for u in t]
    assert len(corners)==sum(sides)=={'triangle':3,'trapezoid':4,'parallelogram':4,'hexagon':6}[shape]
    pairs=sum(sides[k] and sides[k+1] for k in range(0,6,2))
    assert pairs=={'triangle':0,'trapezoid':1,'parallelogram':2,'hexagon':3}[shape]
    # Compute twice the coordinate area below x+y=z by inclusion-exclusion.
    def below(z):
        return sum((1 if x==a else -1)*(1 if y==c else -1)*max(z-x-y,0)**2
                   for x in (a,b) for y in (c,d))
    area=below(f)-below(e)
    tiles=data['tiles']
    assert len(tiles)==n
    assert all(len(t)==3 and all(type(v) is int for v in t) and t[2]!=0 for t in tiles)
    assert sum(s*s for x,y,s in tiles)==area>0
    if data.get('t_perfect',True):
        assert len(set(t[2] for t in tiles))==n  # no translated pair
    distinct=len(set(abs(t[2]) for t in tiles))
    assert distinct==n-(5 if shape=='triangle' else 4)
    boxes=[]
    for x,y,s in tiles:
        box=[tuple(sorted((w,w+s))) for w in (x,y,x+y)]
        assert all(u<=l<h<=v for (u,v),(l,h) in zip(bounds,box))
        if n<=1000:boxes.append(box)
    # The winding-number identity proves exact coverage for every order.
    # Smaller witnesses also get a separate pairwise separation test.
    oriented_boundaries(tiles,bounds)
    for box,other in combinations(boxes,2):
        assert any(h<=l2 or h2<=l for (l,h),(l2,h2) in zip(box,other))
    return f'{shape}, {n} tiles, {distinct} sizes, all checks passed'

if __name__=='__main__':
    for name in sys.argv[1:] or ['-']:
        print(check(json.load(sys.stdin if name=='-' else open(name))))
