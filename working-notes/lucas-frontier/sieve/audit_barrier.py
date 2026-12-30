"""Integer checks for barrier.md. No dependencies outside Python."""
from math import gcd

def mag(a,b):
    return min(a % b, -a % b)

def projection(Y):
    rows = list(range(1,Y+1,2))
    keep = []
    for d in reversed(rows):
        if not sum(y%d==0 for y in keep)%2:
            keep.append(d)
    for d in rows:
        assert sum(y%d==0 for y in keep)%2 == 1
    for h in rows:
        for k in rows:
            assert sum(gcd(y,h)==k for y in keep)%2 == int(k==h)
    return len(rows)**2

def lift(d,r,L,lam,y,t,b):
    # x=t/b. Count directly through the L lifts.
    a=gcd(y,L)
    vals=[mag((L-(2*j+1)*y)*b+lam*y*t,2*L*b)*d for j in range(L)]
    if L*b*r in vals:
        return 0
    c=mag((L//a)*r,2*d)
    assert (sum(v<L*b*r for v in vals)%2 ==
            1 ^ int(mag(lam*(y//a)*t,2*b)*d < b*(d-c)))
    return 1

if __name__ == '__main__':
    p=sum(projection(Y) for Y in range(1,140))
    n=lifts=hits=0
    for d in range(3,81):
        g=d&-d
        f=d//g
        if f==1: continue
        for r in range(1,d,2):
            if gcd(r,d)>1: continue
            if d<=17:
                for L in range(2,66,2):
                    for y in range(1,35,2):
                        for lam in (1,2,5):
                            lifts+=lift(d,r,L,lam,y,19,101)
            for i in range(18):
                for s in range(18):
                    n+=1
                    if any((r*2**s-d+sign*2**i*r)%(2*d)==0
                           for sign in (-1,1)):
                        assert i!=s and 2**min(i,s)==g
                        assert pow(2,abs(i-s),f) in (1,f-1)
                        hits+=1
    print("Projection entries, lift rows, congruences, hits:",p,lifts,n,hits)
