"""Finite checks for low-turns.md, Python 3.10+."""
from functools import cache
from math import gcd
from collections import Counter
from check_transfer import primes, odd_sf, terms, witness
@cache
def floor_bit(m,z):
    return sum((2*z*i)//m for i in range(m//4+1,m//2+1) if gcd(i,m)==1)%2
def bits(m,missing,a):
    shifts=[1,2,4] if a==0 else [1,4]
    for p in missing: shifts+=[p*t for t in shifts]

    seen={}

    for i in range(1,m):
        b=sum(floor_bit(m,x*i%m) for x in shifts)%2
        g=gcd(i,m)
        if seen.setdefault(g,b)!=b:return True
    return False
def census(B=500):
    c=Counter(); d=Counter()
    for p in range(2,B+1,4):
        for b in range(1,B+1,4):
            if gcd(p,b)!=1:continue
            D=odd_sf(b*((p//2)**2+b))
            d[D]+=1
            seq=terms(p,-b,120)
            for n in range(13,121):
                if n%4==0:continue
                a=int(n%2==0);m=n>>a
                S=tuple(t for t in primes(D) if m%t)
                if bits(m,S,a):
                    assert witness(p,-b,seq,n),(p,b,D,m,a)
                    c[a]+=1
    print('Primitive parts',c,'D class counts',d.most_common(10))
if __name__=='__main__':
    assert __debug__
    census()
    for D in (1,3,5,7,15):
        for a in range(2):
            print('D',D,'a',a,[m for m in range(5,1001,2) if not bits(m,tuple(t for t in primes(D) if m%t),a)])
