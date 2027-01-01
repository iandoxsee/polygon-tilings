"""Sample the new progressions beyond the finite prime certificate."""
from math import gcd, isqrt
from functools import cache

def factors(x):
    q=2
    while q*q<=x:
        if x%q==0:
            yield q
            while x%q==0:x//=q
        q+=1
    if x>1:yield x

def check(P,Q,n):
    assert P*P>4*Q and gcd(P,Q)==1
    @cache
    def pair(k):
        if k==0:return 0,1
        u,v=pair(k//2)
        a=u*(2*v-P*u)
        b=v*v-Q*u*u
        return (b,P*b-Q*a) if k&1 else (a,b)
    value=pair(n)[0]
    for old in [P*P-4*Q]+[pair(n//p)[0] for p in factors(n)]:
        h=gcd(old,value)
        while h>1:
            value//=h
            h=gcd(h,value)
    assert isqrt(value)**2!=value
    print('P',P,'Q',Q,'n',n,'primitive remainder bits',value.bit_length())

if __name__=='__main__':
    assert __debug__
    p=100003
    assert list(factors(p))==[p]
    for P,mul in [(8,2),(8,3),(8,4),(14,1),(14,2),(14,8)]:
        check(P,15,p*mul)
    # The two open classes can still be checked individually.
    for P,mul in [(8,1),(14,4)]:
        check(P,15,p*mul)
