"""Exact checks for semiprime-proof.md. Run with python3 check_semiprime.py."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd

def arguments(q, c, e):
    """All homogeneous pairs of (5), including signs."""
    yield q*c, e
    yield c, q*e
    for v in [e,-e]:
        for k in ([1,2] if q == 5 else [1]):
            # Clear common denominators in (c/k,v).
            d = c-k*v
            yield 2*q*k*v,d
            yield q*k*v,d
            yield q*c,d
            if k==2:
                yield d,q*k*v
                yield d,q*c

def axis(c,e,r):
    assert c%r or e%r
    return 0 if c%r==0 else 2 if e%r==0 else 1

def contributions(q,r,x,z1,z2):
    # Produce the terms of (4) from the homogeneous maps, without using
    # the hand table. Normalize each full argument up to sign, since its
    # sign is independent of x for the chosen x=3,4.
    for (a,b),v,w in zip(arguments(q,x,1), arguments(q,z1,1),
                         arguments(q,z2,1),strict=True):
        s,t=axis(*v,r),axis(*w,r)
        if (s==0) != (t==0):
            yield abs(Q(b,a))
        if (s==2) != (t==2):
            yield abs(Q(a,2*b))

def uncancelled(values):
    return sorted(v for v,n in Counter(values).items() if n%2)

def parity(values,p):
    return sum(v.numerator*pow(v.denominator,-1,p)%p for v in values)%2

def table():
    rows=[uncancelled(contributions(5,3,x,1,0)) for x in (3,4)]
    assert uncancelled(rows[0]+rows[1])==sorted(map(Q,
       '5/3 5/2 15/4 2/15 4/15 1 3/2 1/3 3 1/6 1/30 1/4 3/10 1/10'.split()))
    assert all(v.numerator<17 and 120%(2*v.denominator)==0
               for row in rows for v in row)
    for d in range(120):
        if gcd(d,120)==1:
            assert [parity(row,d+120) for row in rows]==[0,1]
    print("All 32 residue classes pass equation (6)'s odd parity check.")

def exact(p,r):
    m=p*r
    def crt(x,z):
        return x+p*((z-x)*pow(p,-1,r)%r)
    @cache
    def centered(c,e):
        # -1/2 times the bracket of A(ct)B(et). Use integer numerators.
        def term(v):
            s=0
            for i in range(v):
                a,b=c*i%v,e*i%v
                if a:
                    s+=(2*a-v)*(2*b-2*v*(2*b>v))
            return Q(-s,8*v)
        a=term(m)-term(p)-term(r)
        assert a.denominator%2
        return a.numerator%2
    def j(c,e):
        assert gcd(gcd(c,e),m)==1
        # Normalize by units.
        d=crt(pow((e%p or c%p),-1,p),pow((e%r or c%r),-1,r))
        return centered(c*d%m,e*d%m)
    for x in range(p+1):
        for z in range(r+1):
            c=crt(x if x<p else 1,z if z<r else 1)
            e=crt(int(x<p),int(z<r))
            assert j(c,e)==j(2*e,c)
            assert j(c,e)^j(e,c)==j(c-e,e)^j(c-e,c)
            for q in (3,5):
                if m%q:
                    assert sum(j(a,b) for a,b in arguments(q,c,e))%2==0
    def h(n,x):
        return sum(2*x*i//n for i in range(n//4+1,n//2+1) if gcd(i,n)==1)%2
    for g in (1,p,r):
        assert len({j(x,1)^h(m,x) for x in range(m) if gcd(x,m)==g})==1
    assert len({j(crt(a,0),1)^h(p,a)^h(p,a*pow(r,-1,p)%p)
                for a in range(1,p)})==1
    for a in range(1,p):
        assert j(crt(r*a,1),r)==j(crt(r*a,0),1)
    s=crt(-1,1)
    miss=len({h(m,s*a)^h(m,a) for a in range(m) if gcd(a,m)==1})==1
    assert miss==(m==15)

def small():
    for m,s,u,t1,t2 in [(21,13,5,1,0),(33,10,5,0,1),(39,25,11,1,0)]:
        def T(x):
            return sum(j*x*u//m-j*x//m for j in range(m//4+1,m//2+1)
                       if gcd(j,m)==1)%2
        assert s%3==1 and s%(m//3)==m//3-1
        assert (T(1),T(s))==(t1,t2)
    for x in range(15):
        for u in range(1,30,2):
            if gcd(u,15)==1:
                assert sum(j*a*u//15-j*a//15 for j in (4,7)
                           for a in (x,4*x))%2==0
    print("Direct floor checks passed at 15, 21, 33, 39.")

if __name__=='__main__':
    assert __debug__, "Run without -O"
    table()
    small()
    primes=[3,5,7,11,13,17,19,23,29,31]
    pairs=[(p,r) for p in primes for r in primes if p>r]
    for p,r in pairs:
        exact(p,r)
    print(f"Exact centered sums, projections and distribution identities passed at {len(pairs)} levels.")
