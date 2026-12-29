"""Check the digit tables for return-support.md. Here p represents q.
Python 3.10+ standard library. Run with assertions enabled.
"""
import sys
R=int(sys.argv[1])
assert R in (5,7)
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor, gcd, lcm

TESTS=[(a,v) for u in [1,2,4,3,6] for v in (1,R) for a in (u,-u)]
TESTS += [(a,v) for v in (2,3,4,6) for u in (1,2,3,4,6) if gcd(u,v)==1 for a in (u,-u)]
TESTS += [(1,8),(-1,8),(3,8),(-3,8),(1,12)]

def area2(poly):
    return sum(poly[j-1][0]*y - poly[j-1][1]*x for j,(x,y) in enumerate(poly))


def split(poly,a,v):
    """Clip a convex polygon to each nonempty open strip i<a*x+v*y<i+1.
    Retain its closure. A shared positive perturbation of y handles ties.
    """
    heights = [a*x+v*y for x,y in poly]
    total = 0
    for i in range(floor(min(heights)),ceil(max(heights))):
        points = []
        for j,s in enumerate(heights):
            t = heights[j-1]
            x,y = poly[j]
            z,w = poly[j-1]
            for edge in ((i,i+1) if s>t else (i+1,i)):
                if min(s,t)<edge<max(s,t):
                    k = (edge-t)/(s-t)
                    points.append((z+(x-z)*k,w+(y-w)*k))
            if i<=s<=i+1:
                points.append((x,y))
        assert len(points)>=3
        area = area2(points)
        assert area>0 and all(i<=a*x+v*y<=i+1 for x,y in points)
        total += area
        yield tuple(points), i
    assert total == area2(poly)


@cache
def refine(poly,a,v):
    return [(q,I,J) for section,J in split(poly,0,v)
            for q,I in split(section,a,v)]


def reduced(a,v,I,J,p,b,d):
    return evaluate(a,v,I,J,p%(2*R*abs(a)*v),b%(4*R*v),d%(2*R*abs(a)))


@cache
def evaluate(a,v,I,J,p,b,d):
    c = (-a*pow(p,-1,2*v))%(2*v)
    val = sum(c*j//v for j in range(1,b+1) if j%R)
    for i in range(min(I,0)+1,max(I,J)+1):
        s = (i*p*pow(a,-1,v))%v

        # C(U)-C(L) counts L<j<=U congruent to s mod v with R not dividing j.
        def C(t):
            return sum((t-r)//(R*v) for r in range(s,R*v,v) if r%R)

        if a>0:
            val += C(b) - C(0 if i<=J else (i*p-v*d-1)//a)
        else:
            mid = (v*d-i*p)//(-a)
            if i>0:
                val += C(b if i<=I else mid)-C(0)
            else:
                val -= C(b)-C(mid)
    for w in (1,R):
        r = c*w%v
        val += int(2*r>v or (2*r==v and a>0) or (r==0 and a<0))
    return val%2


def search():
    P,B,D = 1,1,1
    rectangle = ((F(0),F(0)),(F(R,2),F(0)),(F(R,2),F(1,2)),(F(0),F(1,2)))
    states = [(0,0,0,rectangle)]
    print("a t q_mod b_mod d_mod rows")
    for a,v in TESTS:
        L,K,M = lcm(P,2*R*abs(a)*v),lcm(B,4*R*v),lcm(D,2*R*abs(a))
        new = []
        for p0,b0,d0,poly in states:
            for p in range(p0,L,P):
                if gcd(p,L)!=1 or not any((p-h)%gcd(L,8*R*R)==0 for h in (1,-1)):
                    continue
                for b,d in product(range(b0,K,B),range(d0,M,D)):
                    for q,I,J in refine(poly,a,v):
                        if reduced(a,v,I,J,p,b,d)==0:
                            new.append((p,b,d,q))
        P,B,D,states = L,K,M,new
        print(a,v,L,K,M,len(states),flush=True)
        if not states:
            return
    raise AssertionError(states[:1])


def direct_check():
    """Sample the fraction formulas against the original floor sums."""
    from random import Random
    gen = Random(556)
    count = 0
    for q in ((199,401) if R==5 else (1567,2351)):
        for a,t in TESTS:
            ell = (a+(-a*pow(q,-1,2*t)%(2*t))*q)//t
            for _ in range(40):
                b = gen.randrange(q*R//2+1)
                d = gen.randrange(q//2+1)
                I,J = (a*b+t*d)//q,t*d//q
                act = sum((ell*j+d)//q for j in range(1,b+1) if j%R)
                act += sum(2*(ell*w%q)>q for w in (1,R))
                assert reduced(a,t,I,J,q,b,d)==act%2
                count += 1
    print("direct checks",count)


if __name__ == "__main__":
    assert __debug__
    direct_check()
    search()
