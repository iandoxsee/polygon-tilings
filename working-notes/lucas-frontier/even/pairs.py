"""Check the argument at squarefree levels with exact rationals. Python 3.10+."""
from math import gcd
from fractions import Fraction as F
from functools import cache
from sympy import divisors, mobius

def even(x):
    return x.numerator % 2 == 0

def level(k):
    divs = [(v,int(mobius(k//v))) for v in divisors(k)]
    units = [i for i in range(1,k) if gcd(k,i)==1]
    upper = [i for i in units if k < 4*i < 2*k]
    def floor(x):
        x %= k
        if x%2 == 0:
            x += k
        return sum(x*i//k for i in upper)
    def saw(x,v):
        return 2*(x%v)-v if x%v else 0
    @cache
    def D(v,c,e):
        return F(sum(saw(i*c,v)*saw(i*e,v) for i in range(v)),4*v)
    @cache
    def I(c,e):
        return sum(mu*(D(v,c%v,e%v)-D(v,c%v,(2*e)%v))/2 for v,mu in divs)
    a=b=0
    for x in range(1,k):
        for u in units:
            y = x*u%k
            assert even(I(y,2)-I(x,2)-floor(y)+floor(x))
            a += 1
        for y in range(1,k):
            z = (x-y)%k
            if not z or gcd(x,y,k)>1:
                continue
            assert I(x,y)+I(y,x)+I(z,y)-I(z,x)==0
            b += 1
    assert any(not even(I(x,1)) for x in range(1,k)) or any(
        not even(I(x,y)) for x in range(1,k) for y in range(1,k) if gcd(x,y,k)==1)
    return a,b

levels = [k for k in range(5,92,2) if mobius(k)]
out = [level(k) for k in levels]
print("Squarefree levels:",len(levels))
print("Quarter differences:",sum(a for a,b in out))
print("Signed four-term identities:",sum(b for a,b in out))
