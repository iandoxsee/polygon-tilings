from fractions import Fraction as Q
from math import gcd
from sympy import divisors,mobius
from random import Random
from collections import Counter
from functools import lru_cache
rng=Random(912)
stats=Counter()
for k in range(5,1001,2):
    if not mobius(k):continue
    ds=[(v,int(mobius(k//v))) for v in divisors(k)]
    def centered(a,v):return (a+v//2)%v-v//2
    @lru_cache(2000)
    def I(c,e):
        return -sum(m*Q(sum(((2*(c*x%v)-v) if c*x%v else 0)*centered(e*x,v) for x in range(1,v//2+1)),2*v) for v,m in ds)
    if k==5:print([I(2,1),I(1,2),I(1,1),I(1,2)])
    for z in range(40):
        c,e=rng.sample(range(1,k),2)
        while gcd(c,e,k)!=1:c,e=rng.sample(range(1,k),2)
        assert I(c,e)+I(e,c)+I(c-e,e)-I(c-e,c)==0
        stats['signed']+=1
        if I(c,e).denominator%2==0:stats['half']+=1
        x=c if c%2 else c+k
        u=rng.randrange(1,2*k,2)
        while gcd(u,k)!=1:u+=2
        F=sum(x*u*i//k-x*i//k for i in range(k//4+1,k//2+1) if gcd(i,k)==1)
        assert (I(x*u,2)-I(x,2)-F).numerator%2==0
        stats['floor']+=1
        if gcd(x,k)>1:stats['nonunit']+=1
print(stats)
