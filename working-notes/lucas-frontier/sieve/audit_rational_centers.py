"""Check the list rescaling, hit identity and quarter sign test. Python 3."""
from math import gcd
from itertools import combinations
from math import prod
assert __debug__


def check_progression(m,K,d):
    units = [x for x in range(1,m//2+1) if gcd(x,m)==1]
    W = [x for x in units if (x<=K)!=(d*x<m)]
    if not W:
        return False
    b = sorted(abs(d*x-m) for x in W)
    c,D = b[0]%d,b[-1]
    assert c in (m%d,-m%d)
    assert b == [i for i in range(c,D+1,d) if gcd(i,m)==1]
    assert 2*D<m
    for s in (1,2,3,4,m//3,m-1):
        if gcd(s,m)==1:
            assert hits(b,s,m,K)==hits(W,d*s,m,K)
    for s in range(11*K//(10*D)+1, (13*K-1)//(10*D)+1):
        if gcd(s,m)==1:
            assert hits(b,s,m,K)==sum(i<=K//s for i in b)
    return True


def hits(b,s,m,K):
    return sum(min(s*i%m,-s*i%m)<=K for i in b)


def quarter(m):
    # Find a nonzero upper-quarter test. The probe x need not be a unit.
    pos = [x for x in range(1,m//2+1) if gcd(x,m)==1]
    for u in range(3,2*m,2):
        if gcd(u,m)>1:
            continue
        for x in range(1,2*m,2):
            if x==m:
                continue
            signs = [(j,(u*x*j//m+x*j//m)%2) for j in pos]
            assert sum(v for _,v in signs)%2==0
            if sum(v for j,v in signs if 4*j>m)%2:
                return
    raise AssertionError(m)


inputs = [prod(a) for k in (2,3) for a in combinations(
          [3,5,7,11,13,17,19,23,29,31,37],k) if prod(a)<1600]
count=0
for m in inputs:
    quarter(m)
    for d in (3,4,6):
        if gcd(m,d)!=1:
            continue
        for K in range(m//d-m//(4*d),m//d+m//(4*d)+1):
            count+=int(check_progression(m,K,d))
print('Quarter moduli and nonempty short lists',len(inputs),count)
m,K=101*103,2607
assert check_progression(m,K,4)
assert [hits(list(range(1,26,4)),s,m,K) for s in (120,130)]==[6,5]
