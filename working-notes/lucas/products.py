"""Whole products of Jacobi symbols versus floor predictions.
No local transport formula is used to compute either side.
"""
from math import gcd, prod, isqrt
from functools import cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

def symbol(a,b):
    assert b>0
    b//=b&-b
    s=1
    while b>1:
        a%=b
        assert a
        while a%2==0:
            if b%8 in (3,5):
                s=-s
            a//=2
        if a%4==b%4==3:
            s=-s
        a,b=b,a
    return s

@cache
def bit(m,x):
    x%=m
    if not x%2:
        x+=m
    assert gcd(x,m)==1
    return sum(x*i//m+2*x*i//m for i in range(m//6+1,m//3+1))%2

def H(n,b,x):
    ans=0
    for d in range(1,n+1):
        if n%d:
            continue
        h=gcd(d,x)
        m=d//h
        if b<2:
            # H(x) = j(x)+j(x/3)
            ans^=bit(m,x//h)^(m%8 in (3,5))
        else:
            ans^=bit(m*3**b,x//h)^bit(m*3**(b-1),x//h)
    return ans

def test(P,C,n,b,w):
    ds=[i for i in range(1,n+1) if n%i==0]
    I=[d*3**k for d in ds for k in ([0] if b==0 else [b,b-1])]
    s=3 if b==1 else 1
    U,V=[0,1],[2,P]
    for a in U,V:
        for j in range(2,1+4*w*max(max(I),3*n,120)):
            a.append(P*a[-1]+C*a[-2])
    def char(t,arr,r=1):
        return prod(symbol(t,arr[w*r*i]) for i in I)

    for t in (1,3,5,7,11,13,15,19,21,31,35,n):
        if b>=2 and t%3==0:
            continue
        g=gcd(n,t)
        if g!=n or b>=2:
            if gcd(t//g,U[w*s*g])==1:
                sig=char(U[w*s*t]//U[w*s*g],U)
                assert sig==(-1)**(H(n,b,s*t)^H(n,b,s*g)),(P,C,n,b,w,t,'odd')
                counts["odd"]+=1
        v=t if b>=2 else 2*t
        sig=char((1 if b>=2 else 2)*V[2*w*s*v],V)
        assert sig==(-1)**H(n,b,4*s*v),(P,C,n,b,w,t,'twice')
        counts["twice"]+=1
        for r in (2,4):
            # Compare with a baseline to remove all t-independent factors.
            sig=char(U[w*r*s*t]//U[w],V,r)
            base=char(U[w*r*s*n]//U[w],V,r)
            def delta(i):
                return H(n,b,s*i)^H(n,b,2*s*i)
            assert sig*base==(-1)**(delta(t)^delta(n)),(P,C,n,b,w,t,r)
            counts['higher']+=1
        counts['nonunit test positions']+=g>1

counts=Counter()
for P,C in [(1,1),(5,1),(1,5),(3,5),(1,13),(5,-3),(13,-7),(3,17),(1,9),(7,-11)]:
    for n,b,w in [(35,0,1),(35,1,1),(35,2,1),(5,2,5),(7,3,1),(35,0,5),(55,1,1)]:
        test(P,C,n,b,w)
print(dict(counts))

# Check all subsets of the first 16 ordinary positive-index Lucas numbers.
L=[2,1]
for i in range(2,17):
    L.append(L[-1]+L[-2])
solutions=[]
for mask in range(1<<16):
    ids=tuple(i+1 for i in range(16) if mask>>i&1)
    x=prod(L[i] for i in ids)
    if isqrt(x)**2==x:
        solutions.append(ids)
assert solutions==[(),(1,),(3,),(1,3)]
print("Lucas square subsets through 16:",solutions)
