"""Independent integer checks of the inert-prime sign calculation. Python 3 and SymPy."""
from functools import lru_cache
from math import gcd
from sympy import cyclotomic_poly, divisors, factorint, mobius, primerange, symbols

x = symbols('x')

@lru_cache(None)
def lucas(P, n):
    if n < 2:
        return n
    k = n // 2
    if n % 2:
        return lucas(P, k+1)**2-3*lucas(P, k)**2
    return lucas(P, k)*(P*lucas(P,k)-6*lucas(P,k-1))

@lru_cache(None)
def C(P,n):
    num,den = 1,1
    for d in divisors(n):
        mu = mobius(n//d)
        if mu == 1:
            num *= lucas(P,d)
        elif mu == -1:
            den *= lucas(P,d)
    assert num % den == 0
    return num//den

def mul(z,t):
    a,b=z
    c,d=t
    return a*c+3*b*d, a*d+b*c

@lru_cache(None)
def coefficients(n):
    return tuple(map(int,cyclotomic_poly(n,x,polys=True).all_coeffs()))

@lru_cache(None)
def D(P,n):
    # Evaluate the symmetric Laurent polynomial using companion traces.
    c=coefficients(n)
    j=(len(c)-1)//2
    assert c==c[::-1] and len(c)==2*j+1
    terms=[c[j]]
    u,v=2,P
    for k in range(1,j+1):
        terms.append(c[j+k]*v)
        u,v=v,P*v-3*u
    a,b=0,0
    for t in terms:
        a,b=3*b+t,a
    assert a*a-3*b*b==C(P,n)
    return a,b

def red(z,l):
    return z[0]%l,z[1]%l

def power(z,k,l):
    w=(1,0)
    while k:
        if k&1:
            w=red(mul(w,z),l)
        z=red(mul(z,z),l)
        k//=2
    return w

def leg(a,l):
    t=pow(a,(l-1)//2,l)
    return -1 if t==l-1 else t

counts=[0,0,0]
for n in list(range(5,430))+[5**3*7,5*17*13,29*11,29*5*7,7**2*11]:
    if gcd(n,6)!=1: continue
    factors=factorint(n)
    if len(factors)<2: continue
    for P in [4,8,10,14,16]:
        d=D(P,n)
        assert red(d,2)==(1,0)
        counts[0]+=1
        for l,v in factors.items():
            if leg(3,l)!=-1: continue
            h=n//(l**v)
            dh=D(P,h)
            assert red(d,l)==power(dh,(l-1)*l**(v-1),l)
            assert power(d,(l+1)//2,l)==(leg(C(P,h),l)%l,0)
            counts[1]+=1
            if P==8 and l in (5,29):
                j=(len(coefficients(h))-1)//2
                assert leg(C(P,h),l)==(-1)**j
                counts[2]+=1

assert lucas(10,5)%17 and C(10,65)%17==6
asym=0
for q in primerange(5,600):
    if q%18!=13: continue
    assert leg(C(10,5*q),17)==-1
    assert C(10,5*q)%17==6*pow(3,4*((q-13)//18),17)%17
    for e in (1,2):
        assert leg(C(10,17**e*q),5)==1
        asym+=1
print('Mixed norms, inert reductions, P=8 special symbols:',counts)
print('P=10 conflicting sign pairs:',asym)
