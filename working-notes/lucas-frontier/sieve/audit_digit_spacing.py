"""Exact checks for digit-spacing.md, no third-party dependencies."""
from math import gcd
from collections import Counter
from itertools import combinations

def mask(z,a,q):
    y=[0]*q
    for j in range(-z,z+1):
        y[j%q] ^= int(gcd(j,a)==1)
    return y

masks=gaps=floors=0
for a,q in [(5,23),(5,31),(7,29),(7,43),(15,61),(21,83)]:
    if q<=4*a: continue
    h=(q-1)//2
    y=[0]*q
    for z in range(a*q//2+1):
        if gcd(z,a)==1:
            y[z%q]^=1
            y[-z%q]^=1
        c={i for i in range(q) if y[i]!=y[(i-a)%q]}
        assert len(c)<=2*a
        assert bool(c-{0,a}) == (0<z<a*q//2)
        if not c: continue
        masks+=1
        # Group digits by equal translated prefix sums. Check every RHS at once.
        vals=[0]
        for l in range(1,h+1):
            vals.append(vals[-1]^sum(y[l*x%q]<<x for x in range(1,h+1)))
        cnt=Counter(j-i for i,j in combinations(range(h+1),2) if vals[i]==vals[j])
        for d,n in cnt.items():
            assert n<=a*2**d*d*(d-1)
            gaps+=n
for a,q,b in [(5,11,2),(7,13,2),(5,7,3),(5,23,2)]:
    D=a*q**b
    for k in range(0,D//2+1,7):
        y=mask(k,a,q)
        for i in range(1,b):
            M=a*q**(b-i)
            d=k//M%q
            d=min(d,q-1-d)
            for t in range(2,2*q,2):
                x=-pow(t,-1,q)
                f=sum(((1+t*M)*j)//(q*M)+((1-t*M)*j)//(q*M)
                      for j in range(1,k+1) if gcd(j,D)==1)
                assert (f-sum(y[1:q//2+1])-sum(y[l*x%q] for l in range(1,d+1)))%2==0
                floors+=1
print(masks,'nonconstant masks,',gaps,'equal-prefix pairs,',floors,'paired floor checks')
