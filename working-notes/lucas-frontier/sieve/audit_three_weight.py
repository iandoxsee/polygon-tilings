"""Finite arithmetic examples for three-weight.md. Ian Doxsee used Astra 6.3 extensively."""
from math import isqrt, log2, sqrt
from itertools import product
for p, n in [(719,20),(1201,50),(199,100)]:
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert 35%p
    a,b=0,1
    hits=[]
    for i in range(1,101):
        if b%p==0:
            hits.append(i)
        if i==100 and p==199:
            assert b == 38009 and b%(p*p)
        a,b=b,(b-9*a)%(p*p)
    assert hits[0]==n and hits[-1]==100
    print(p, hits)

# Numerical diagnostics for the reported examples only.
def g(x):
    return (1+sqrt(1-x*x))/(4*x*x)

for powers in [(3,), (9,), (27,), (3**6,5**8)]:
    B=sum(map(log2,powers))
    weights=[log2(t)/B for t in powers]
    u=min(abs(sum(a*b for a,b in zip(weights,signs)))
          for signs in product([-1,1],repeat=len(weights)))
    assert (weights[0]>=1/3 and B>g(u/2)) == (powers!=(3,))
    print(powers, 'share',weights[0], 'log2 Q',B,'threshold',g(u/2))
