"""Conditional totals. Rerun with scaling_census.py in this directory."""
from scaling_census import B,stage,gcd,Counter,odd_sf

def extended(p,q):
    s=stage(p,q)
    if s==99 and p%4==2 and q<0 and q%4==3:
        return 7
    return s
via={}
for q in range(-31,32,2):
    for p in range(1,B+1):
        if gcd(p,q)>1 or p*p<=4*q:continue
        s=extended(p,q)
        u,v,w=2,p,q
        while v<=B and abs(w)<=B:
            u,v,w=v,p*v-q*u,w*q
            if v<=B and abs(w)<=B and v%2==0:
                via[v,w]=min(s,via.get((v,w),99))
hist=Counter()
for p in range(2,B+1,2):
    for q in range(-999,1000,2):
        if p*p<=4*q or gcd(p,q)!=1:continue
        hist[min(extended(p,q),via.get((p,q),99))]+=2
assert sum(hist[i] for i in range(1,7))==1890860-1499778
assert sum(hist.values())-hist[0]==787848
print('disjoint gains',sorted(hist.items()))
for i in (2,6,7):
    total=1499778+sum(hist[j] for j in range(1,i+1))
    print('stage',i,total,round(total*100/2433528,3))
