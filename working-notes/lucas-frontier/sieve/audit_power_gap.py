"""Check both overlap formulas by actual group operations. No asymptotic inference."""
from itertools import combinations
from math import gcd, prod

assert __debug__
count = 0
for k in range(2, 5):
    for ps in combinations((3, 5, 7, 11, 13, 17, 19, 23), k):
        m = prod(ps)
        H = m//2
        for X in range(1,min(H,50)):
            for e in (1,2):
                if e==2 and X%2==0: continue
                B=e*m
                L={x for x in range(1,X+1) if gcd(x,B)==1}
                for s in range(1,min(60,(m-1)//X)):
                    if gcd(s,B)>1: continue
                    actual=sum(min(s*x%m, -s*x%m) in L for x in L)
                    assert actual==sum(gcd(z,B)==1 for z in range(1,X//s+1))
                    if e==2:
                        T={x for x in range(H-(X+1)//2+1,H+1) if gcd(x,m)==1}
                        assert {m-2*x for x in T}==L
                        assert actual==sum(min(s*x%m, -s*x%m) in T for x in T)
                    count+=1
print("Overlap identities checked",count)
m,X=11*29,55
for s in (2,3,4):
    assert (s+1)*X<m
    print(s, X//s, sum(gcd(x,m)==1 for x in range(1,X//s+1)))
