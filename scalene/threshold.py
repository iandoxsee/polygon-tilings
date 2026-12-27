"""Check the three large triangle shapes and strip counts in the 60-degree note."""
from math import gcd


def check(a,b,c):
    assert 0 < a < c < b and gcd(a,b) == 1 and a*a+b*b-a*b == c*c
    x,y = c*c,a*b
    p = (a*a,0)
    ring = [(0,0),(0,y),(x,y),(x+y,0)]
    def sq(p,q):
        u,v = p[0]-q[0],p[1]-q[1]
        return u*u+u*v+v*v
    for i,k in enumerate((a,c,b)):
        l,r = ring[i:i+2]
        assert sorted([sq(l,r),sq(l,p),sq(r,p)]) == [(k*j)**2 for j in (a,c,b)]
    R = (b+a-1)//a
    for r in range(R,2*R):
        assert (b-a)*a+(r*a-b)*b == r*y-x and r*a >= b
    return 3*R, 3*((a*a+b*b-a-b+y-1)//y)


assert check(45,77,67) == (6,9)
for t in range(3,301,3):
    s = 3*t+1
    u,v,w = 2*s*t+t*t,s*s-t*t,s*s+s*t+t*t
    assert check(v,u+v,w) == (6,9)
print('60-degree trapezoids: example and 100 primitive triples checked')
