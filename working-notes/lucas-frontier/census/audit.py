"""Cross-check the matrix without importing the generator. Run after census.py."""
from collections import Counter
from math import gcd,isqrt
import csv
if not __debug__: raise SystemExit("Enable assertions")
def sq(n):return n>=0 and isqrt(n)**2==n
def tier(p,q):
    if p*q==0 or gcd(p,q)>1 or (q==1 and p<=2):return 0
    if p*p<4*q:return 1
    if p%2==1:
        if q%16 in (4,8,12) or q%2 or q in (16,64,144,400,576,784):return 4
        if abs(q)%4==2:return 3
    elif (p%4==0 and sq(q)) or (sq(-q) and sq(2*p*p-8*q)):return 2
    return 1

# A separate computation of samples, by companion matrices.
parents={}
seen=set()
for p in range(1,1001):
    for q in range(-31,32):
        t=tier(p,q)
        if t<2:continue
        a,b,c,d=p,-q,1,0
        for k in range(2,40):
            a,b,c,d=p*a-q*c,p*b-q*d,a,b
            u,v=a+d,a*d-b*c
            if u>1000 or abs(v)>1000:break
            parents[u,v]=max(t,parents.get((u,v),0))
            seen.add((u,v,p,q,k))
        else:raise AssertionError
with open("samples.csv") as f:
    rows=csv.reader(f)
    next(rows)
    assert {(int(u),int(v),int(p),int(q),int(k)) for u,v,_,_,p,q,k,_ in rows}==seen
cnt=Counter()
with open("pairs.csv") as f:
    rows=csv.reader(f)
    axis=range(-1000,1001)
    assert list(map(int,next(rows)[1:]))==list(axis)
    for i,row in zip(axis,rows,strict=True):
        assert int(row[0])==i and len(row)==2002
        for j,tag in zip(axis,row[1:]):
            p=abs(i)
            direct=tier(p,j)
            expected=max(direct,parents.get((p,j),0))
            assert tag in ('ZGD','CXY','LNV','KU','ABEFHIJWST')[expected],(i,j,tag)
            cnt[tag]+=1
with open('legend.csv') as f:
    assert cnt=={r['code']:int(r['ordered_pairs']) for r in csv.DictReader(f)}
phi=list(range(1001))
for i in range(2,1001):
    if phi[i]==i:
        for j in range(i,1001,i):phi[j]-=phi[j]//i
assert sum(cnt.values())-sum(cnt[c] for c in 'ZGD')==4*(2*sum(phi)-1)-4==2433528
print(sum(cnt.values()),'cells checked,',len(seen),'sample formulas checked')
