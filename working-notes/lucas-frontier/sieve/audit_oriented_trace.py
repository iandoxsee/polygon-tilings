"""Formal mod-2 checks. Exponent pairs encode Laurent monomials in z^i,z^j."""
from collections import Counter
from math import gcd,prod
from sympy import factorint

def mul(*polys):
    acc = {(0,0)}
    for p in polys:
        c = Counter((a+b,r+s) for a,r in acc for b,s in p)
        acc = {t for t in c if c[t]%2}
    return acc

def eta(i,j):
    return {(i,j)} ^ {(-i,-j)}

x,y = eta(1,0),eta(0,1)
a,b = {(-1,0)}, {(0,-1)}
num = mul(a,x)^mul({(0,1)},y)^mul(x,y)
actual = mul(mul(x,x)^mul(y,y),num)^mul(x,x,x,a)^mul(y,y,y,b)^mul(y,y,y,y)
assert actual == mul(x,y,eta(1,1)^mul(x,x)^mul(y,y))
terms = [(1,1),(3,1),(3,-1),(1,3),(1,-3)]
expected = eta(2,0)^eta(0,2)^eta(2,2)
for t in terms[1:]:
    expected ^= eta(*t)
assert actual == expected

for n in range(5,401,2):
    L = n//prod(factorint(n))
    def c(r):
        return gcd(n,r) == L
    def R(j):
        return sum(c(r+s*j) for r,s in terms)%2
    assert R(1)==c(1) and R(-1)==0
    for j in range(1,n):
        if gcd(n,j)==1:
            assert R(j)^R(-j) == c(1+j)^c(1-j)
print('Laurent identity, trace expansion and folded correction passed.')
