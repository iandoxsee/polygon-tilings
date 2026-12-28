"""Exact local and path checks for unrestricted.md. Python 3.10+, standard library."""
from functools import cache
from fractions import Fraction as F
from math import gcd
from random import Random
from collections import Counter
assert __debug__
counts = Counter()

@cache
def divisors(n):
    a, p, out = n, 2, [(n, 1)]
    while p*p <= a:
        if a%p == 0:
            out += [(d//p,-s) for d,s in out]
            while a%p == 0: a //= p
        p += 1
    if a>1: out += [(d//a,-s) for d,s in out]
    return out

def saw(x,m):
    return 2*(x%m)-m if x%m else 0

@cache
def full(v,c,d):
    return F(sum(saw(c*x,v)*saw(d*x,v) for x in range(v)),4*v)

def weight(n,c,d):
    return sum(mu*full(v,c%v,d%v) for v,mu in divisors(n))

def bit(n,c,d):
    y=(weight(n,c,d)-weight(n,c,2*d))/2
    assert y.denominator%2
    return y.numerator%2

def J(n,c):
    return sum(c*i//n for i in range(n//6+1,n//2+1) if gcd(i,n)==1)%2

def transfer(n,add):
    N=3*n if add else n
    assert len(divisors(n))>=4
    for c in range(1,2*n,2):
        if add:
            x=next(x for x in (c,c+2*n,c+4*n) if x%3)
            assert bit(N,x,3)==J(n,c)
        else:
            if c%3==0: continue
            assert bit(N,c,1)^bit(N//3,c,1)==J(n,c)
        counts["interval identities"]+=1
    for x in range(1,N,2):
        if x%3==0: continue
        for d in range(1,N//3+1,1 if N < 180 else N//50):
            if gcd(N,x,3*d)!=1: continue
            if add:
                assert bit(N,x,3*d)==bit(n,x,d)^bit(n,x,3*d)
            else:
                assert bit(N,x,3*d)==bit(n//3,x,d)
            counts["projective tripling tests"]+=1

def s(a,C):
    return F(sum(saw(i,C)*saw(i*a,C) for i in range(C)),4*C*C)

@cache
def jordan(n):
    return sum(mu*v*v for v,mu in divisors(n))

def periods(n,a,C):
    assert C%n==0 and gcd(a,C)==1
    r=12*(jordan(n)*s(a,C)-sum(mu*v*s(a,C//v) for v,mu in divisors(n)))
    assert r.denominator==1
    return int(r)

def path(a,C):
    vertices=[(a,C)]
    while C>1:
        b=(-pow(a,-1,C))%C
        a,C=(a*b+1)//C,b
        vertices.append((a,C))
    vertices.append((1,0))
    v=vertices[::-1]
    out=[v[0]]
    for (x,u),(y,w) in zip(v,v[1:]):
        if x%2 and y%2: out.append((x+y,u+w))
        out.append((y,w))
    return out

def path_sum(n,vs):
    a,C=vs[-1]
    v=divisors(n)
    Y=F(0)
    for (x,u),(y,w) in zip(vs,vs[1:]):
        assert x*w-u*y==1
        Y+=weight(n,u,w)
    R=periods(n,a,C)
    expr=-R+3*(jordan(n)-sum(mu*d for d,mu in v))*(len(vs)-2)
    for i in range(1,len(vs)-1):
        c=vs[i][1]
        k,rem=divmod(vs[i-1][1]+vs[i+1][1],c)
        assert not rem
        term=sum(mu*(gcd(d,c)**2-d*d) for d,mu in v)
        assert term%16==0
        expr+=k*term
    assert 12*Y==expr
    counts["exact weighted path sums"]+=1
    return Y,R

def compare(n,a,C):
    vs=path(a,C)
    assert all((x+y)%2==1 for (x,u),(y,w) in zip(vs,vs[1:]))
    ws=[(x,2*y) if x%2 else (x//2,y) for x,y in vs]
    Y,R=path_sum(n,vs)
    Z,S=path_sum(n,ws)
    t=sum(bit(n,w,u) if x%2 else bit(n,u,w) for (x,u),(y,w) in zip(vs,vs[1:]))
    assert ((Y-Z)/2).denominator%2
    assert ((Y-Z)/2).numerator%2==t%2
    assert (R-S-8*t)%16==0
    counts["halving congruences"]+=1
    if t%2: counts["nonzero halving bits"]+=1
    return t%2

rng=Random(8391)
for n in (35,55,65,77,85,91,119,143,385):
    transfer(n,True)
for n in (45,63,99,117,135,153,189,225,315,405):
    transfer(n,False)
for N in (105,165,231,1155,45,63,99,135,189,315,405,945):
    nonzero=False
    for m in range(1,15):
        C=2*N*m
        for _ in range(3):
            a=rng.randrange(1,C,2)
            while gcd(a,C)>1: a=rng.randrange(1,C,2)
            b=compare(N,a,C)
            if N%9==0: b^=compare(N//3,a,C)
            nonzero |= bool(b)
    assert nonzero, N
    counts["levels with an explicit nonzero obstruction"]+=1
    full.cache_clear()
for label,value in counts.items(): print(label,value)


# Direct nonzero examples on the precise principal congruence subgroup.
print("L  a  b  C  d  signed-period  edges")
for L,k,t in [(45,7,3),(63,8,3),(105,8,1),(135,7,1),(165,7,1),
              (231,8,3),(315,11,2),(405,7,3),(945,11,2),(1155,9,7)]:
    C=2*L*k
    a=1+2*L*t
    d=pow(a,-1,2*L*C)
    b=(a*d-1)//C
    assert a*d-b*C==1 and all(x%(2*L)==0 for x in [a-1,b,C,d-1])
    period=periods(L,a,C)-periods(L,a,2*C)
    parity=compare(L,a,C)
    if L%9==0:
        period-=periods(L//3,a,C)-periods(L//3,a,2*C)
        parity^=compare(L//3,a,C)
    assert period%16==8 and parity==1
    print(L,a,b,C,d,period,len(path(a,C))-1)
    full.cache_clear()
