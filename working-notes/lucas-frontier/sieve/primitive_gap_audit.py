"""Exact finite checks for primitive-gap.md (no asymptotic conclusions)."""
from sympy import primerange, primitive_root, divisors
from itertools import combinations
def gcd(a,b):
    while b:
        if a.bit_length()<b.bit_length(): a,b=b,a
        a ^= b<<(a.bit_length()-b.bit_length())
        if not a: return b
    return a
def times(a,b):
    return sumx(a<<i for i in range(b.bit_length()) if b>>i&1)
def sumx(seq):
    x=0
    for y in seq: x ^= y
    return x
def rank(rows):
    basis={}
    for x in rows:
        while x and x.bit_length() in basis:x^=basis[x.bit_length()]
        if x: basis[x.bit_length()]=x
    return len(basis)
N=0
for q in primerange(5,350):
    d=(q-1)//2; g=primitive_root(q); P=(1<<d)+1
    fold=lambda x:min(x%q,(-x)%q)
    R=[r for r in divisors(d) if r>1 and len(divisors(r))==2]
    for R0 in [R,[r for r in R if r!=2]]:
        S=[1]; L=1
        for r in R0:
            L=times(L,1+(1<<(d//r)))
            S+= [fold(x*pow(g,d//r,q)) for x in S]
        assert len(set(S))==len(S)
        for p in range(2,d+1):
            assert (set(S)=={fold(x*p) for x in S}) == (2 in R0 and p*p%q==q-1)
        for j in (q//5,q//7):
            y=sum((1<<i) for i in range(d) if fold(pow(g,i,q))<=j)
            # reversed polynomial for the forward cyclic-shift convention
            yr=sum(1<<((-i)%d) for i in range(d) if (y>>i)&1)
            # Check rank by degree of gcd with the shifted word.
            zs=sumx(sum(1<<i for i in range(d) if fold(s*pow(g,i,q))<=j) for s in S)
            target=d-(gcd(times(yr,L),P).bit_length()-1)
            assert rank([((zs<<i)|(zs>>(d-i)))&(P-2) for i in range(d)])==target
            N+=1
print(N,'filter/rank checks passed')
