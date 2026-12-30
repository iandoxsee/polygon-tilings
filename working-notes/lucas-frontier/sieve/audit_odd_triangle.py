"""Integer checks of the odd-list triangle identities."""
from math import gcd
from random import Random
from sympy import isprime

def odd(B,d):return {y for y in range(1,B+1,2) if gcd(y,d)==1}
def mag(x,d):return min(x%d,-x%d)
def trial(M,q,K,t):
    m=M*q
    s=t+4
    X=m-2*K-2
    Y=M-2*(K//q)-2
    Z=abs(2*(K%M)+1-M)-1
    assert Z==M-2*min(K%M,M-1-K%M)-2
    if Y<=0 or 2*s>=M or 2*s*X>=m or s*(2*Y+abs(2*Z-M))>=M or gcd(t*s,m)>1:return
    U,V,W=odd(Y,M),odd(Z,M),odd(X,m)
    def value(a,b):
        u=a*pow(b,-1,M)
        return sum((mag((u+(u%2==0)*M)*y,2*M) in V) for y in U)
    for a,b,c in [(t,4,s),(s,t,4),(t,s,4)]:
        assert value(a,b)+value(c,b)==len(U)
        for y in U:
            k=(b-a*y)*pow(M,-1,2*b)
            j=(b-c*y)*pow(M,-1,2*b)
            assert mag(k,2*b)+mag(j,2*b)==b
            assert (mag(k,2*b)<b/2)==(mag(a*y+k*M,2*b*M)<=b*Z)
    for a,b in [(4,t),(4,s),(s,t)]:
        u=a*pow(b,-1,m)
        if u%2==0:u+=m
        hits=sum(mag(u*y,2*m) in W for y in W)
        assert hits==(len(odd(X//s,m)) if a==s else 0)
    return len(U)%2,len(odd(X//s,m))%2

rng=Random(887)
C=[0]*4
for M in [101,143,155,221,283,385,427,505]:
    for e in (-1,1):
        q=next(2*i*M+e for i in range(1,1000) if isprime(2*i*M+e))
        m=M*q
        for i in range(2000):
            K=(M//2-rng.randrange(1,6))*q+rng.randrange(q)
            out=trial(M,q,K,rng.randrange(5,33,2))
            if out is not None:C[2*out[0]+out[1]]+=1
print('Checks by (lower weight, upper odd count) parity:',C)
assert min(C)>0
