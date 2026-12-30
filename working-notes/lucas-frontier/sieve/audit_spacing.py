"""Independent small-conductor test using packed polynomials over F_2."""
from math import gcd
from functools import cache
from sympy import divisors, factorint, mobius

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def divrem(a,b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        s = a.bit_length() - b.bit_length()
        q ^= 1 << s
        a ^= b << s
    return q,a


def mul(a,b):
    p = 0
    while b:
        t = b & -b
        p ^= a << (t.bit_length()-1)
        b ^= t
    return p


@cache
def phi(n):
    v = (1 << n) + 1
    for d in divisors(n)[:-1]:
        v,r = divrem(v,phi(d))
        assert r == 0
    return v


def inv(a,b):
    u,v = 1,0
    while b:
        q,r = divrem(a,b)
        a,b = b,r
        u,v = v,u ^ mul(v,q)
    assert a == 1
    return u


def audit(n,q,m):
    J = [j for j in range(1,n//2+1) if gcd(j,n)==1]
    def eta(j):
        return (1 << (j%n)) ^ (1 << (-j%n))
    g = phi(n)
    delta = [0]
    ds = [h for h in divisors(n) if h>1 and mobius(n//h)]
    for a in range(1,n):
        z = 0
        for i in J:
            z ^= mul(eta(2*i),inv(eta(a*i),g))
        z = divrem(z,g)[1]
        assert z in (0,1)
        delta.append(z)
        predicted = 0
        for h in ds:
            if gcd(a,h)==1:
                predicted ^= abs((pow(a,-1,h)+h//2)%h-h//2) & 1
        assert predicted == z
    # Use a different basis of differences, comparing to the first
    # positive representative of each residue class modulo m.
    def rows(values):
        return sum((values[a]^values[(a-1)%m+1])<<a for a in range(1,n))
    target = rows(delta)
    bits = 0
    seen = {}
    for i,j in enumerate(J):
        assert bits not in seen
        seen[bits] = i
        bits ^= rows([(a*j-(2*a*j+n)//(2*n))&1 for a in range(n)])
    assert bits == 0
    if n==15:
        # (P,Q)=(1,2), index 30, z=3/2, only position one retained.
        assert seen[target]==1
    else:
        assert target not in seen


if __name__ == '__main__':
    count = 0
    for n in range(15,202,2):
        f = factorint(n)
        if len(f)<2:
            continue
        q = max(f)
        audit(n,q,n//q**f[q])
        count += 1
    print("Polynomial and prefix checks passed for",count,"conductors")
