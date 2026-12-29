"""Finite sanity checks for quartic-return.md. Standard library only."""
from itertools import product
from collections import Counter
from fractions import Fraction

def primes(n):
    return [p for p in range(2,n+1) if all(p % i for i in range(2,int(p**.5)+1))]

def primitive_root(q):
    divs=[p for p in primes(q) if (q-1)%p==0]
    return next(u for u in range(2,q) if all(pow(u,(q-1)//p,q)!=1 for p in divs))

# Exact arithmetic in Z[X]/(X²-X+1), X the primitive sixth root.
powers=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def trace_norm(q,w):
    t=[powers[(w*(i-(q-1)//2))%6] for i in range(q)]
    val,b=map(sum,zip(*t))
    assert b==0
    return val

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def rad(n):
    out=1
    for p in primes(n):
        if n%p==0:
            out*=p
    return out

count=Counter()
for q in primes(1000):
    if q%8!=1:
        continue
    u=primitive_root(q)
    classes={pow(u,h,q):h%4 for h in range(q-1)}
    assert pow(u,(q-1)//2,q)==q-1
    norm=[trace_norm(q,w) for w in range(6)]
    tn=1 if q%3==1 else -1
    assert norm==[q,1,tn,1,tn,1]
    count['norms']+=6
    for eps in [1]:
        ratio=eps*pow(u,(q-1)//4,q)%q
        roots=[h for h in range(q) if h*h%q==ratio]
        assert len(roots)==2 and all(pow(h,4,q)==q-1 for h in roots)
        count['inertia roots']+=2
    for chi in [1,-1]:
        for H in divisors(q-chi):
            k=rad(H)
            if H<=6 or k<=2 or H//k%3==0:
                continue
            r=max([d for d in primes(k) if k%d==0 and d>3]+[2])
            assert k%r==0
            for w0 in [1,2]:
                w=(w0*(H//k)*q)%6
                t=Fraction(1)
                for e in divisors(k):
                    mobius=(-1)**sum(1 for p in primes(k//e) if (k//e)%p==0)
                    t*=Fraction(norm[w*e%6])**mobius
                assert t==1
                count['dyadic norms']+=1
                if chi==-1:
                    continue
                assert classes[r]%2==0
                # Each orbit term tracked as a four-bit vector. The ratio
                # shifts the vector once and adds the original vector.
                masks=Counter()
                for e in divisors(k):
                    b=min(w*e%6,-w*e%6)
                    masks[b]^=1<<classes[e]
                eps=1
                for b,x in masks.items():
                    ratio=x^((x<<1)%16)^(x>>3)
                    assert ratio in (0,15)
                    if ratio==15 and norm[b]==-1:
                        eps*=-1
                count['ratio signs']+=1
                if q%3==1:
                    assert eps==1
                if eps==-1 and w0==2:
                    assert q%24==17 and k==r and r>3 and classes[r]==2
                    count['negative sign excluded mod 3']+=1
# In F9 = F3[i], test all possible reductions of the roots.
def mul(x,y):
    a,b=x
    c,d=y
    return ((a*c-b*d)%3,(a*d+b*c)%3)

def power(x,j):
    r=(1,0)
    while j:
        if j%2:
            r=mul(r,x)
        x=mul(x,x)
        j//=2
    return r

for q in primes(1000):
    if q%24!=17:
        continue
    for a,b in product(range(3),repeat=2):
        x=(a,b)
        assert power(x,q)==x
        if x!=(0,0):
            # No order with an odd prime factor.
            assert power(x,8)==(1,0)
        count['F9 fixed points']+=1
    assert all((q*y*y)%3!=1 for y in range(3))

for signs in product([-1,1],repeat=4):
    if signs[0]*signs[1]*signs[2]*signs[3]==-1:
        assert abs(sum(signs))==2
        assert signs[:2]!=signs[2:]
        assert signs[:2]!=tuple(-x for x in signs[2:])
        count['negative norm rows']+=1
assert count['negative sign excluded mod 3']>0
for name,n in sorted(count.items()):
    print(name,n)

# Check the mod 8 trace argument directly from the cyclotomic polynomials.
from functools import cache

@cache
def cyclo(n):
    if n==1:
        return [-1,1]
    p=next(p for p in primes(100) if n%p==0)
    b=cyclo(n//p)
    a=[0]*(p*(len(b)-1)+1)
    a[::p]=b
    if (n//p)%p==0:
        return a
    c=[0]*(len(a)-len(b)+1)
    for i in range(len(c)-1,-1,-1):
        h=a[i+len(b)-1]
        c[i]=h
        if h:
            for j,x in enumerate(b):
                a[i+j]-=h*x
    assert not any(a)
    return c

def traces(x):
    u,v=2,x
    while True:
        yield u
        u,v=v,(x*v-u)%8

@cache
def normalized(m,y):
    c=cyclo(m)
    i=len(c)//2
    series=traces(y)
    next(series)
    return (c[i]+sum(a*b for a,b in zip(c[i+1:],series)))%8

def trace(x,t):
    u,v=2,x
    for _ in range(t):
        u,v=v,(x*v-u)%8
    return u

tests=0
for q in primes(100):
    if q<11:
        continue
    for chi in [-1,1]:
        for H in divisors(q-chi):
            if H<=8 or rad(H)==2:
                continue
            k=rad(H)
            for t in [H//k*q,H//k*q*q]:
                for x in [1,2,3,5,6,7]:
                    y=trace(x,t)
                    assert normalized(k*q,y)==1, (q,H,t,y)
                    tests+=1
print('normalized trace values mod 8',tests)
