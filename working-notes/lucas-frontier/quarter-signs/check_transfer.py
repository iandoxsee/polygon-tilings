"""Finite checks for transfer.md. Pure Python 3.10+, no analytic assumptions."""
from collections import Counter
from functools import cache
from math import gcd, isqrt

def classify(P,v):
    b=P+2*v
    if b%16==0: return 'large'
    if b%8==0: return 'middle'
    if (b//4)*v%4==3: return 'critical'
    return 'untreated'

@cache
def primes(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return tuple(out)

def odd_sf(n):
    d=1
    for p in primes(n):
        if p==2: continue
        while n%p==0:
            n//=p
            d=d//p if d%p==0 else d*p
    return d

@cache
def test(m, missing):
    j=[i for i in range(m//4+1,m//2+1) if gcd(i,m)==1]
    shifts=[1,2]
    for p in missing: shifts+=[p*t for t in shifts]
    def f(x): return sum((x*t*k)//m for t in shifts for k in j)%2
    # The doubled argument ensures period m. Once different bits occur
    # in the same gcd class their inputs differ by an odd unit.
    seen={}
    for x in range(1,m):
        g=gcd(x,m)
        b=f(2*x)
        if seen.setdefault(g,b)!=b:return True
    return False

def terms(p,q,bound):
    a=[0,1]
    for _ in range(2,bound+1):a.append(p*a[-1]-q*a[-2])
    return a

def primitive_part(p,q,u,n):
    w=u[n]
    for d in (p*p-4*q,*(u[n//t] for t in primes(n))):
        while (g:=gcd(w,d))>1:w//=g
    return w

def witness(p,q,u,n):
    w=primitive_part(p,q,u,n)
    return isqrt(w)**2!=w

if __name__=='__main__':
    assert __debug__
    print("Positive P, Q=v², P=2 mod 4, real, eligible, both coefficients <=1000")
    pairs=[(p,v) for p in range(2,1001,4) for v in range(1,32,2)
           if p>2*v and gcd(p,v)==1]
    print(Counter(classify(p,v) for p,v in pairs))
    checks=Counter()
    for p,v in pairs:
        row=classify(p,v)
        if row=='untreated': continue
        D=odd_sf(v*(p+2*v))
        u=terms(p,v*v,96)
        for n in range(13,97):
            m=n//(n&-n)
            if m<=3 or row=='middle' and n%2: continue
            missing=tuple(t for t in primes(D) if m%t)
            if test(m,missing):
                assert witness(p,v*v,u,n),(p,v,n,D)
                checks[row]+=1
    print("Passing tests verified against primitive parts",checks,sum(checks.values()))
    for p,ns in [(10,(16,20,24)),(30,(16,24))]:
        u=terms(p,1,24)
        for n in ns:
            assert witness(p,1,u,n)
            print((p,1,n),primitive_part(p,1,u,n))
    targets=[(p,v) for p,v in pairs if classify(p,v) in ('large','critical')
             and odd_sf(v*(p+2*v))==3]
    assert len(targets)==43
    for p,v in targets:
        u=terms(p,v*v,24)
        for n in (16,20,24):
            assert witness(p,v*v,u,n)
    print("D=3, Large or Critical, residuals 16,20,24 passed for",len(targets),"pairs")
