"""Exact checks of the half-interval identity and both paths from it.
No elliptic curves or modular form calculations are used here.
"""
from math import gcd
from fractions import Fraction
assert __debug__

def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,p))]

def rows(m):
    return [i for i in range(1,(m+1)//2) if gcd(m,i)==1]

def J(m,x):
    return sum(i*x//m for i in rows(m) if 6*i>m)%2

def z(m,x):
    return (x+m//2)%m-m//2

def j(m,c,d):
    # ((x/m)) = (2*(x mod m) - m)/(2*m) away from multiples.
    if c%m==0:
        return 0
    value = -sum((2*((i*c)%m)-m)*z(m,i*d) for i in rows(m))
    assert value%2==0
    return Fraction(value,2*m)

def const(m):
    return sum(2*i-m for i in rows(m) if 6*i>m)//2

a=b=s=h=0
for m in range(5,701,2):
    if len(factors(m))<2:
        continue
    if m%3 or m%9==0:
        assert const(m)%2==0
    else:
        continue
    h+=1
    for c in range(1,2*m,2):
        if c==m:
            continue
        w=j(m,c,3)-3*j(m,c,1)
        assert 2*w==sum(2*((i*c)%m)-m for i in rows(m) if 6*i>m)
        assert w%2==J(m,c)
        a+=1
        if m%3:
            assert j(m,c,3)==j(m,(c*pow(3,-1,m))%m,1)
            b+=1
        elif c%3:
            for d in (1,3,5,7):
                assert j(m,c,3*d)==3*j(m//3,c,d)
                s+=1
print(h,'levels with two or more prime factors')
print(a,'exact and parity identities with nonzero odd arguments')
print(b,'unit scaling checks at levels coprime to three')
print(s,'distribution checks at levels divisible by nine')
