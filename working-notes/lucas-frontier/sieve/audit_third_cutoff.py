"""Short-list and floor identities from third-cutoff.md. Python 3, assertions on."""
from itertools import combinations
from math import gcd, prod
from collections import Counter

assert __debug__


def ab(x, m):
    return min(x%m,-x%m)


def signs(m, units):
    # Reconstruct both masks directly from least absolute residues.
    third = {x for x in units if 3*x > m}
    pre = {x for x in units if 3*ab(2*x,m) > m}
    sixth = {x for x in units if 6*x > m}
    assert third.isdisjoint(pre)
    assert third | pre == sixth
    assert {ab(2*x,m) for x in pre} == third
    for x in range(1, 2*m, 2):
        if x==m: continue
        for u in range(1, 2*m, 2):
            if gcd(u,m)>1: continue
            J = {j for j in units if ((u*x*j//m+x*j//m)%2)}
            assert len(J)%2==0
            if len(sixth & J)%2:
                assert (len(third & J)+len(pre & J))%2
                return
    raise AssertionError(m)


def short(m, units, d, K):
    W = [x for x in units if (x <= K) != (d*x < m)]
    if not W: return 0
    g = gcd(m,d)
    h,M = d//g,m//g
    sign = 1 if d*K>m else -1
    R = {(sign*(h*v-M))%d for v in range(g) if gcd(v,g)==1}
    D = max(abs(h*j-M) for j in W)
    T = [b for b in range(1,D+1) if b%d in R and gcd(b,M)==1]
    assert T == sorted(abs(h*j-M) for j in W)
    X = h*K+M if sign==1 else h*(m-K)-M-1
    # Check only positions where the two inequalities in §3 apply.
    if sign==1 and 13*X-10*M>=10*h*(m-K): return 0
    if sign==-1 and 10*M+13*X>=10*h*(m+K): return 0
    n=0
    for s in range(d-1,(13*X-1)//(10*D)+1,d):
        if gcd(s,M)!=1: continue
        assert gcd(s,m)==1
        hits=sum(ab(s*j,m)<=K for j in W)
        count=sum(b<=X//s for b in T)
        assert count==(hits if sign==1 else len(W)-hits)
        n+=1
    return n


if __name__=='__main__':
    counts=Counter()
    n=0
    for t in (2,3,4):
        for ps in combinations([3,5,7,11,13,17,19,23,29,31],t):
            m=prod(ps)
            if m>2000: continue
            n+=1
            U=[x for x in range(1,m//2+1) if gcd(m,x)==1]
            signs(m,U)
            if m==35:
                assert [x for x in U if 3*x>m]==[12,13,16,17]
                assert [x for x in U if 3*ab(2*x,m)>m]==[6,8,9,11]
            for d in (3,4,6):
                for K in range(m//d-m//40,m//d+m//40+1):
                    counts[d,3 if m%3==0 else 1]+=short(m,U,d,K)
    print('Moduli checked',n)
    print('Hit counts checked',sum(counts.values()),sorted(counts.items()))
