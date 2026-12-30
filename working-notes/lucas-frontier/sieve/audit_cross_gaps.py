"""Verify identities independently of the missing-witness hypothesis."""
from math import gcd
from random import Random


def mag(x,m):
    return min(x%m,-x%m)


def trial(M,q,t,K):
    s=t+2
    m=M*q
    D=min(K%M,M-1-K%M)
    J=K//q
    if 2*s>=M or 2*s*K>=m or gcd(s*t,m)>1:
        return
    if any(mag(b*D,M)<=s*J for b in (2,t,s)):
        return
    def prefix(K,m):
        return {j for j in range(1,K+1) if gcd(j,m)==1}
    def overlap(X,Y,u,m):
        return sum(mag(u*y,m) in X for y in Y)%2
    X=prefix(K,m)
    U,V=prefix(D,M),prefix(J,M)
    W=set()
    for x in X:
        W.symmetric_difference_update({mag(x,M)})
    assert W==U^V
    mixed=big=0
    for a,b in ((s,t),(2,t),(2,s)):
        u=a*pow(b,-1,m)
        B=overlap(U,V,u,M)^overlap(V,U,u,M)
        assert B==overlap(W,W,u,M)^overlap(U,U,u,M)^overlap(V,V,u,M)
        mixed^=B
        assert overlap(X,X,u,m)==len(prefix(K//max(a,b),m))%2
        big^=overlap(X,X,u,m)
    assert mixed==0 and big==len(prefix(K//t,m))%2
    return big


rng=Random(1309)
counts=[0,0]
for M,q in ((29,59),(35,71),(51,101),(55,109),(105,211),(173,347),
            (215,859),(385,769)):
    assert q%M in (1,M-1)
    for i in range(500):
        t=rng.randrange(5,min(51,M//2-2),2)
        out=trial(M,q,t,rng.randrange(q,M*q//(2*t+4)))
        if out is not None:
            counts[out]+=1
print("Triangle comparisons by no-wrap parity:", *counts)
assert min(counts)>20
