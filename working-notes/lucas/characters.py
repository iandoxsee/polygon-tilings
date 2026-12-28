"""Test the transport formulas independently of the Fibonacci floor formulas."""
from math import gcd
from collections import Counter
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions")

def jac(x,n):
    assert n%2==1 and n>0
    s=1
    x%=n
    while x:
        k=(x&-x).bit_length()-1
        x>>=k
        if k%2 and n%8 in (3,5):
            s=-s
        if x%4==n%4==3:
            s=-s
        x,n=n%x,x
    return s if n==1 else 0

def odd(z):
    return z//(z&-z)

@cache
def seq(P,C):
    u,v=[0,1],[2,P]
    for x in (u,v):
        for j in range(2,520):
            x.append(P*x[-1]+C*x[-2])
    return u,v

def check(P,C):
    u,v=seq(P,C)
    a,b=seq(P,1)
    z=jac(2,abs(C))
    E=jac(C,P)
    c=(v[3]&-v[3]).bit_length()-1
    A=jac(-1,odd(v[3]))*jac(-1,odd(b[3]))
    Z=jac(2,odd(v[3]))*jac(2,odd(b[3]))
    counts['sequences']+=1
    counts['third trace valuation '+str(c)]+=1
    for m in range(1,32,2):
        for t in range(1,32):
            g=gcd(m,t)
            if t%2 and g==1:
                ratio=jac(u[t],odd(u[m]))*jac(a[t],odd(a[m]))
                assert ratio==z**(m%3==0 and t%3==2),(P,C,m,t,'odd')
                counts['odd']+=1
            ratio=jac(v[2*t],odd(v[m]))*jac(b[2*t],odd(b[m]))
            target=E**t*z**(c*t*(m%3==0))
            if g%3:
                target*=z**(g%3==2)*A**(m%3==0)
            else:
                target*=Z*z**((g//3-1)//2)
            assert ratio==target,(P,C,m,t,'twice')
            counts['twice']+=1
            if t%2:
                for r in (2,4,8,16):
                    ratio=jac(u[r*t],odd(v[r*m]))*jac(a[r*t],odd(b[r*m]))
                    assert ratio==(E*z**(g%3==0))**(r==2),(P,C,m,t,r,'higher')
                    counts['higher']+=1
    if C!=1:
        seq.cache_clear()

counts=Counter()
for C in range(-47,106,4):
    for P in range(1,34,2):
        if gcd(P,C)==1 and P*P+4*C>0:
            check(P,C)
for k in range(4,16):
    # Make the 2-part of V3 arbitrarily large.
    P=1
    C=((1 if k%2==0 else 5)*2**k-1)//3
    check(P,C)
for key in sorted(counts):
    print(key,counts[key])
