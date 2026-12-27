"""Check Roldán's Conjecture 6.3 by direct geometry. Python 3.9+, no packages.
Run python check_hexagons.py 30 to check sides 2 through 30.
Uses the structural dichotomy of arXiv:2612.12915, Theorem 1. No analytic
estimates, wedge-area formulas or near-optimum pruning in the enumeration.
"""
from math import isqrt
from itertools import combinations
import sys

def formula(n):
    x = isqrt(3*n*n)
    def T(t):
        e = abs(t*t-3*n*n)
        r = (t-n)%4
        g = (3*n-t)*min(r,4-r)
        assert (3*e+g)%2 == 0
        return max(g,(3*e+g)//2)
    if x+1 == 2*n:
        return T(x)
    a,b = x*x-n*n,(x+1)**2-n*n
    areas = a,b,6*n*n-a-b
    return min(T(x),T(x+1),max(areas)-min(areas))

# Axial lattice basis at 60 degrees. A point is (a,b,-a-b).
def clip(poly,i,c,sign):
    """Keep sign*(coordinate[i]-c) >= 0. Intersections are integral."""
    out=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        s,t = sign*(p[i]-c),sign*(q[i]-c)
        if s>=0:
            out.append(p)
        if s*t<0:
            w=tuple((s*y-t*x)//(s-t) for x,y in zip(p,q))
            assert all((s-t)*z==s*y-t*x for x,y,z in zip(p,q,w))
            out.append(w)
    return out

def area(p):
    return abs(sum(x*v-y*u for (x,y,_),(u,v,_) in zip(p,p[1:]+p[:1])))

def signature(p):
    # Six rotations and one mirror generate all lattice isometries up to shifts.
    # Any congruence here must map a lattice edge direction to another.
    forms=[]
    for _ in range(6):
        for q in (p,[(b,a,c) for a,b,c in p]):
            x,y,_=min(q)
            forms.append(tuple(sorted((a-x,b-y) for a,b,_ in q)))
        p=[(-b,-c,-a) for a,b,c in p]
    return min(forms)

def enumerate_defect(n):
    h=[(n,0,-n),(0,n,-n),(-n,n,0),(-n,0,n),(0,-n,n),(n,-n,0)]
    best=6*n*n
    def test(pieces):
        nonlocal best
        areas=list(map(area,pieces))
        assert sum(areas)==6*n*n
        d=max(areas)-min(areas)
        if min(areas)==0 or d>=best:
            return
        for i,j in combinations(range(3),2):
            if areas[i]==areas[j] and signature(pieces[i])==signature(pieces[j]):
                return
        best=d
    levels=range(1-n,n)
    # Symmetry fixes the first cut direction and the side retained. The
    # reflection exchanging axes 0 and 2 lets us omit axis 2 for the second cut.
    for a in levels:
        cap,rest=clip(h,1,a,1),clip(h,1,a,-1)
        for i in (0,1):
            for b in levels:
                test([cap,clip(rest,i,b,1),clip(rest,i,b,-1)])
    # Both directions of the three 120-degree wedges at each interior vertex.
    for a in levels:
        for b in levels:
            apex=(a,b,-a-b)
            if abs(a+b)>=n:
                continue
            for sign in (1,-1):
                test([clip(clip(h,i,apex[i],sign),i-1,apex[i-1],-sign)
                      for i in range(3)])
    return best

if __name__=='__main__':
    for n in range(2,1+int(sys.argv[1] if len(sys.argv)>1 else 30)):
        d=enumerate_defect(n)
        print(n,d,formula(n),flush=True)
        assert d==formula(n),n
