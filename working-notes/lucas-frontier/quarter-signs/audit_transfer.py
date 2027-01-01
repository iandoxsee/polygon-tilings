"""Additional checks for audit-transfer.md. Requires check_transfer.py."""
from functools import cache
from math import gcd
from collections import Counter
from check_transfer import odd_sf, classify, primes, test, terms, witness
@cache
def single(m,missing):
    j=[a for a in range(m//4+1,m//2+1) if gcd(a,m)==1]
    shifts=[1]
    for p in missing: shifts += [s*p for s in shifts]
    seen={}
    for i in range(1,m):
        g=gcd(i,m)
        bit=sum(2*i*a*s//m for s in shifts for a in j)%2
        if seen.setdefault(g,bit)!=bit:return True
    return False
assert __debug__
passed=Counter()
stronger=Counter()
target=Counter()
for p in range(2,1001,4):
    for v in range(1,32,2):
        if p<=2*v or gcd(p,v)>1:continue
        row=classify(p,v)
        if row=='untreated':continue
        a=terms(p,v*v,96)
        d=odd_sf(v*(p+2*v))
        if d in (1,3):
            target[row,d]+=1
            for n in range(13,97):
                assert witness(p,v*v,a,n)
        if row=='critical':continue
        for m in range(13,97,2):
            missing=tuple(x for x in primes(d) if m%x)
            if single(m,missing):
                assert witness(p,v*v,a,m)
                passed[row]+=1
                if not test(m,missing):stronger[row]+=1
            else: assert not test(m,missing)
print("Stronger odd test",passed,"including successes missed by double test",stronger)
print("D=1 or 3",target,sum(target.values()))
count=0
for p in range(4,1001,2):
    a=terms(p,1,320)
    for n in (8,16,24,20,32,48,40,64,96,80,128,192,160,256,320):
        assert witness(p,1,a,n)
        count+=1
print("Pell and small-odd-part checks",count)
