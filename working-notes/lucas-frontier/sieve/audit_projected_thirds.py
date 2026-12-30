"""Check mixed counts and both orientations of the projection."""
from math import gcd
from random import Random

def dist(i,n):
    return min(i%n,-i%n)
def image(a,b,y,m):
    z=a*y*pow(b,-1,m)%m
    return z if z%2 else m-z
def count(a,b,y,U,R):
    k=(a-b*y)*pow(U,-1,2*a)%(2*a)
    return sum(abs(i*U+b*y)<=a*R for i in range(k-6*a,k+6*a+1,2*a))
def bit(a,b,y,M,r):
    k=(b-a*y)*pow(M,-1,2*b)%(2*b)
    return int(3*dist(k,2*b)<b*r)

rng=Random(223)
counts=[0]*4
for U in (1000003,5000015,7000021):
    M=3*U
    for r,c in ((1,12),(2,6)):
        for t in range(7,205,2):
            if any(gcd(t+i,M)!=1 for i in (-6,0,6,12)):continue
            for b in ((t,t+12) if r==2 else (t-6,t,t+6,t+12)):
                Y=451
                Z=r*U+rng.randrange(-300,301)
                Z-=1-Z%2
                ratios=[u for u in range(c*pow(b,-1,U)%U,M,U) if u%3]
                assert len(ratios)==2
                for y in range(1,Y+1,2):
                    if gcd(y,M)>1:continue
                    if r==1 and b in (t,t+6):
                        v=2*t+6-b
                        assert bit(v,b,y,M,r)==(1^bit(v,2*b,y,M,r)^bit(2*b-v,2*b,y,M,r))
                        counts[0]+=1
                    if r==2:
                        assert bit(b+6,b,y,M,r)^bit(b+12,b,y,M,r)==bit(6,b,y,M,r)
                        counts[1]+=1
                    for a,h,forward in [(b,c,True),(c,b,False)]:
                        actual=sum(image(u,1,y,M)<=Z for u in ratios) if forward else sum(image(1,u,y,M)<=Z for u in ratios)
                        full=count(a,h,y,U,Z)
                        deleted=count(3*a,h,y,U,Z//3)
                        assert actual==full-deleted
                        counts[2]+=1
                        if not forward:
                            assert full==count(a,h,y,U,r*U)
                            assert deleted==count(3*a,h,y,U,r*U//3)
                        else:
                            assert deleted==bit(c,b,y,M,r)
                            if r==1 and y%b==0:
                                j=y//b
                                assert full==int(c*j<=Z-U)+int(-c*j<=Z-U)
                                counts[3]+=1
                            else:assert full==r
print("Third lifts, two-third identities, projection orientations, boundary rows:",*counts)
assert min(counts)>0
