"""Target selected transport and rank cases using an independent recurrence.
Self-contained. Python 3.9+, no third-party imports.
"""
from collections import Counter
from math import gcd,isqrt
from functools import lru_cache
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")
rng=Random(271828)
counts=Counter()

def v2(a):
    return (a&-a).bit_length()-1

def odd(a):
    return a>>v2(a)

def jac(a,n):
    # Signed binary reciprocity.
    assert n>0 and n%2==1
    s=1
    while n>1:
        a%=n
        if not a:
            return 0
        if 2*a>n:
            a=n-a
            if n%4==3:
                s=-s
        k=v2(a)
        a>>=k
        if ((k*(n*n-1))//8 + (a//2)*(n//2))%2:
            s=-s
        a,n=n,a
    return s

def make(P,C):
    @lru_cache(None)
    def U(i):
        if i==2:
            return P
        if i<2:
            return i
        h=i//2
        if i%2:
            return U(h+1)**2 + C*U(h)**2
        return U(h)*(2*U(h+1)-P*U(h))
    def V(i):
        return 2*U(i+1)-P*U(i)
    return U,V

def run(P,C):
    assert P%2 and C%4==1 and gcd(P,C)==1 and P*P+4*C>0
    U,V=make(P,C)
    u,v=make(P,1)
    E=jac(C,P)
    z=jac(2,abs(C))
    c=v2(V(3))
    A=jac(-1,odd(V(3))*odd(v(3)))
    Z=jac(2,odd(V(3))*odd(v(3)))
    counts['sequences']+=1
    counts['negative C']+=C<0
    counts['3 divides D']+=(P*P+4*C)%3==0
    for j in range(48):
        m=2*rng.randrange(30)+1
        if j%4==0:
            m*=3
        # Draw both reflected and nonreflected positions, plus the zero baseline.
        t=[0,m,2*m-1,m+2,2*rng.randrange(48)+1,3*(2*rng.randrange(8)+1)][j%6]
        g=gcd(m,t)
        if t%2 and g==1:
            sig=jac(U(t),odd(U(m)))*jac(u(t),odd(u(m)))
            assert sig==z**(m%3==0 and t%3==2)
            counts['odd tests']+=1
        sig=jac(V(2*t),odd(V(m)))*jac(v(2*t),odd(v(m)))
        if g%3==0:
            target=Z*z**((g//3-1)//2)
        else:
            target=z**(g%3==2)*A**(m%3==0)
        assert sig==target*E**t*z**(c*t*(m%3==0))
        counts['twice tests']+=1
        if t%2==1:
            # Limit bit sizes while testing higher powers than the original script.
            r=1<<rng.randint(1,6 if max(m,t)<=25 else 2)
            sig=jac(U(r*t),odd(V(r*m)))*jac(u(r*t),odd(v(r*m)))
            assert sig==(E*z**(g%3==0))**(r==2)
            counts['higher tests']+=1
            counts['higher at 32 or 64']+=r>=32
    # Test first appearance against the product of ALL earlier terms.
    # Remove repeated valuations by a second or later gcd if necessary.
    earlier=U(2)
    for n in range(3,110):
        y=U(n)
        while (d:=gcd(y,earlier))>1:
            y//=d
        earlier*=U(n)
        counts['full comparisons']+=1
        if isqrt(y)**2==y:
            assert n in (6,12),(P,C,n)
            counts[f'exception {n}']+=1
        if n in (6,12):
            x=P*P+3*C if n==6 else P**4+4*C*P*P+C*C
            while (d:=gcd(x,6))>1:
                x//=d
            assert x==y

# Discriminant 5, 21 or 37, some C far below zero.
for D in [5,21,37]:
    for P in range(1,104,8):
        if gcd(P,D)==1:
            run(P,(D-P*P)//4)
# Extreme values of v_2(V_3).
for k in range(3,19):
    C=(((1 if k%2==0 else 5)<<k)-1)//3
    run(1,C)
for P in (1,3,5,45):
    run(P,1)
for name in sorted(counts):
    print(name,counts[name])


# Check the missing test factor explicitly.
assert jac(71,151)==jac(7,11)==-1
assert jac(142,151)==-1 and jac(14,11)==1
print("The factor 2 changes the comparison on the d=5 layer as claimed")
