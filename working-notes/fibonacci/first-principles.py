"""Verify the finite identities over primitive pairs at small composite levels."""
from functools import cache
from math import gcd
from fractions import Fraction
assert __debug__

def centered(x,m):
    return (x+m//2)%m-m//2

def raw(c,d,m,units):
    return -Fraction(sum((2*(i*c%m)-m)*centered(i*d,m)
                        for i in range(1,m//2+1)
                        if (not units or gcd(i,m)==1) and (c*i)%m),2*m)

def e(v):
    return int(v%8 in [3,5])

def factors(n):
    out=[]
    for p in range(2,n+1):
        if n%p:
            continue
        h=1
        while n%p==0:
            n//=p
            h*=p
        out.append((p,h))
    return out

def bit(t):
    assert t.denominator%2==1
    return t.numerator%2

def test(m):
    fs=factors(m)
    if len(fs)<2:
        return 0,0
    divs=[(m,1)]
    for p,_ in fs:
        divs+=[(v//p,-mu) for v,mu in divs]

    @cache
    def U(c,d,v):
        u=raw(c,d,v,False)
        assert bit(2*u)==e(v//gcd(c*d,v))
        return u

    @cache
    def J(c,d):
        return bit(sum(mu*U(c%v,d%v,v) for v,mu in divs))

    pairs=steps=0
    for c in range(m):
        for d in range(m):
            if gcd(c,d,m)>1:
                continue
            b=raw(c,d,m,True)
            assert b==sum(mu*(m//v)*U(c%v,d%v,v) for v,mu in divs)
            z=0
            if len(fs)==2:
                for (p,h),(r,_) in (fs,fs[::-1]):
                    z^=(r%4==3)*e(p)*(c*d%h!=0)
            assert bit(b)^J(c,d)==z
            assert J(c,d)^J(d,c)^J((c-d)%m,d)^J((c-d)%m,c)==0
            pairs+=1
            for p,h in fs:
                if h!=p or d%p:
                    continue
                L=m//p
                cp=p*((c*pow(p,-1,L))%L)
                D=d//p
                if D%p==0:
                    D+=L
                assert b==-raw(cp,D,m,True)
                steps+=1
    return pairs,steps

data=[test(m) for m in range(3,101,2)]
print(sum(bool(n) for n,s in data),'odd composite levels with at least two prime factors')
print(sum(n for n,s in data),'primitive pairs with parity, correction and four-term checks')
print(sum(s for n,s in data),'exact prime moves')
