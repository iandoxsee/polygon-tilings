"""Actual primes with rank divisible by 9. No cyclotomic factor table."""
from collections import Counter
from math import gcd,isqrt,prod

if not __debug__:
    raise ValueError("Enable assertions")

def fibpair(n,q):
    a,b=0,1
    for bit in bin(n)[2:]:
        c,d=a*(2*b-a)%q,(a*a+b*b)%q
        a,b=(d,(c+d)%q) if bit=='1' else (c,d)
    return a,b

def fib(n,q):
    return fibpair(n,q)[0]

def lucas(n,q):
    a,b=fibpair(n,q)
    return (2*b-a)%q

def f(m,x):
    x%=m
    if not x%2:
        x+=m
    assert gcd(x,m)==1
    return sum(x*i//m+2*x*i//m for i in range(m//6+1,m//3+1))%2

def bit(divisors,l,x):
    v=0
    for d in divisors:
        h=gcd(x,d)
        m=l*d//h
        v^=f(m,x//h)^f(m//3,x//h)
    return v

def character(x,q):
    y=pow(x,(q-1)//2,q)
    assert y in (1,q-1)
    return 1 if y==1 else -1

counts=Counter()
examples={}
for q in range(7,10000,2):
    if any(q%d==0 for d in range(3,isqrt(q)+1,2)):
        continue
    a,b=0,1
    for rank in range(1,q+2):
        a,b=b,(a+b)%q
        if not a:
            break
    assert not a
    if rank%9:
        continue
    two=rank&-rank
    s=rank//two
    l=1
    while s%3==0:
        s//=3
        l*=3
    base=[d for d in range(1,s+1) if s%d==0 and
          all(d%(j*j) for j in range(2,isqrt(d)+1))]
    divisors=base+[q*d for d in base]
    w0=s//base[-1]
    branch='odd' if two==1 else 'twice' if two==2 else 'higher'
    counts[branch+' primes']+=1
    assert (q-1)%rank==0 or (q+1)%rank==0
    examples.setdefault(branch,(q,rank))
    if l>=27: counts['ranks divisible by 27']+=1
    if s>1: counts['further primes in rank']+=1
    if w0>1: counts['repeated primes above 3 in rank']+=1
    for t in (1,5,7,11,base[-1],2*q+3):
        assert bit(divisors,l,q*t)==0
        counts['H(qt)=0']+=1
        for w in (w0,w0*q):
            if two==1:
                g=gcd(t,base[-1])
                z=t//g
                R=lambda h:fib(w*h*z,q)*pow(fib(w*h,q),-1,q)%q
                assert R(g)==R(q*g)!=0
            elif two==2:
                assert lucas(2*w*t,q)==lucas(2*w*q*t,q)!=0
            else:
                j=w*(two//2)*t
                assert fib(j*q,q)==character(5,q)*fib(j,q)%q!=0
                if q%4==1:
                    assert character(fib(j*q,q),q)==character(fib(j,q),q)
                    counts['higher character comparisons']+=1
                    examples.setdefault('higher with q = 1 (mod 4)',(q,rank))
            counts['Frobenius comparisons']+=1
for key in sorted(counts):
    print(key,counts[key])
print("Sample (q, rank) pairs",examples)
assert len(examples)==4
