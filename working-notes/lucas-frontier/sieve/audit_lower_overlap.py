"""Finite checks of ingredients of lower-overlap.md, not of Hilbert reciprocity."""
from math import gcd

def trace(c, j, q):
    # If c = z+1/z then return z^j+z^(-j) in the prime field.
    f, g = 2, c
    for _ in range(j):
        f, g = g, (c*g-f)%q
    return f

def norm(x,d):
    return min(x%d,(-x)%d)

def check(M,q):
    assert q%M in (1,M-1) and all(q%a for a in range(2,q))
    m=M*q
    units=[a for a in range(1,M) if gcd(a,M)==1]
    roots=[c for c in range(q) if trace(c,M,q)==2 and
           all(trace(c,j,q)!=2 for j in range(1,M) if M%j==0)]
    assert len(roots)==len(units)//2
    comparisons=0
    symbols=0
    for u in units:
        if u in (1,M-1):
            continue
        v=pow(u,-1,M)
        for c in roots:
            x=(c-trace(c,u,q))%q
            y=(c-trace(c,v,q))%q
            assert x*y%q
            cq=trace(c,q,q)
            l=x*pow(y,-1,q)%q
            lower=(cq-trace(cq,u,q))*pow(cq-trace(cq,v,q),-1,q)%q
            assert lower==pow(l,q,q)
            assert pow(l*lower,(q-1)//2,q)==1
            symbols+=1
        prefix=[0]
        for t in range(1,(M+1)//2):
            prefix.append(sum(norm(u*x,M)<=t for x in range(1,t+1) if gcd(x,M)==1)%2)
        bit=0
        for k in range((m+1)//2):
            if gcd(k,m)==1:
                bit^=(norm(k*u,M)<norm(k,M))^(norm(k*v,M)<norm(k,M))
            d=min(k%M,M-1-k%M)
            assert bit==prefix[d]^prefix[k//q]
            comparisons+=1
    return comparisons,symbols

if __name__=='__main__':
    totals=[check(M,q) for M,q in [(5,11),(5,19),(7,13),(7,29),(11,23),
            (11,43),(15,29),(15,31),(21,41),(21,43),(35,71),(35,139)]]
    print('folded edge comparisons, local character checks:',*map(sum,zip(*totals)))
