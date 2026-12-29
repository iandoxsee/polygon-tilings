"""Eliminate the two digits for N=3^c p^a, a>=2, c>=1, prime p>=11.
Python 3.10+ standard library. Run with assertions enabled.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor, gcd, lcm

TESTS = [(a,v) for h in range(1,6) for v in range(1,h+1)
         for u in range(1,h+1) if max(u,v)==h and gcd(u,v)==1
         for a in (u,-u)]


def direct(p):
    """Small primes. No fraction formulas, search every possible digit."""
    for d in range(p//2+1):
        # Extend each prefix by one term. An allowed row has a constant bit.
        ls = list(range(2,2*p,2))
        bits = [int(2*(l%p)>p)^int(2*(3*l%p)>p) for l in ls]
        for b in range(3*p//2+1):
            if b%3:
                bits = [z^((l*b+d)//p%2) for l,z in zip(ls,bits)]
            if len(set(bits)) == 1:
                raise AssertionError((p,b,d))
    print("direct",p,"empty")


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
    return evaluate(a,v,I,J,p%(6*abs(a)*v),b%(12*v),d%(6*abs(a)))


@cache
def evaluate(a,v,I,J,p,b,d):
    c = (-a*pow(p,-1,2*v))%(2*v)
    val = sum(c*j//v for j in range(1,b+1) if j%3)
    for i in range(min(I,0)+1,max(I,J)+1):
        s = (i*p*pow(a,-1,v))%v

        # C(U)-C(L) counts L<j<=U congruent to s mod v with 3 not dividing j.
        def C(t):
            return sum((t-r)//(3*v) for r in range(s,3*v,v) if r%3)

        if a>0:
            val += C(b) - C(0 if i<=J else (i*p-v*d-1)//a)
        else:
            mid = (v*d-i*p)//(-a)
            if i>0:
                val += C(b if i<=I else mid)-C(0)
            else:
                val -= C(b)-C(mid)
    for w in (1,3):
        r = c*w%v
        val += int(2*r>v or (2*r==v and a>0) or (r==0 and a<0))
    return val%2


def search():
    P,B,D = 1,1,1
    rectangle = ((F(0),F(0)),(F(3,2),F(0)),(F(3,2),F(1,2)),(F(0),F(1,2)))
    states = [(0,0,0,rectangle,e) for e in (0,1)]
    print("a v p_mod b_mod d_mod rows")
    for a,v in TESTS:
        L,K,M = lcm(P,6*abs(a)*v),lcm(B,12*v),lcm(D,6*abs(a))
        new = []
        for p0,b0,d0,poly,e in states:
            for p in range(p0,L,P):
                if gcd(p,L)!=1:
                    continue
                for b,d in product(range(b0,K,B),range(d0,M,D)):
                    for q,I,J in refine(poly,a,v):
                        if reduced(a,v,I,J,p,b,d)==e:
                            new.append((p,b,d,q,e))
        P,B,D,states = L,K,M,new
        print(a,v,L,K,M,len(states),flush=True)
        if not states:
            return
    raise AssertionError(states[:1])


if __name__ == "__main__":
    for prime in (11,13,17,19,23,29):
        direct(prime)
    search()
