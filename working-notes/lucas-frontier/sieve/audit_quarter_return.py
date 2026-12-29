"""Audit the digit comparison by direct integer division. Python 3.10+, SymPy."""
from bisect import bisect_right
from fractions import Fraction
from math import gcd,prod
from itertools import combinations
from sympy import divisors, factorint, isprime, nextprime, primerange


def weight(h):
    total=0
    for p in factorint(h):
        u=p*p-1
        total+=(u&-u)//8
    return total


def boundary_audit():
    # Do not assume any candidate signs. Directly count every odd boundary
    # over a complete period and classify the reference inverse parities.
    cases=[3*257,3*5*7*11*13,3*5*7*11*13*17*19*23*29]
    for size in (2,3):
        cases.extend(prod(ps) for ps in combinations(primerange(3,48),size))
    counts=[0]*3
    for h in cases:
        W=weight(h)
        ds=divisors(h)
        for t in range(2,10):
            B=1<<t
            J=B//4
            parities={sum(z*d//B for d in ds)%2 for z in range(1,2*B,2)}
            if W>J:
                assert parities=={0}
                counts[0]+=1
            elif W==J:
                assert parities=={1}
                counts[1]+=1
            else:
                assert parities=={0,1}
                counts[2]+=1
            if W>=J:
                # qd can be any odd number > 1 in this inverse calculation.
                for q in range(3,B+2,2):
                    assert sum(2*pow(B,-1,q*d)>q*d for d in ds)%2==0
    assert all(counts)
    print('Odd boundary classifications, W greater / equal / smaller:',counts)


def audit(h,q):
    assert gcd(6,q)==1 and q>h and isprime(q)
    assert all(e==1 for e in factorint(h).values()) and h%2
    w=weight(h)
    N=h*q
    words=[2]+[1<<t for t in range(2,w.bit_length()+2) if 1<<(t-2)<w]
    assert words
    unit=[j for j in range(1,h) if gcd(j,h)==1] if N<=300000 else []
    assert len(unit)%4==0
    def prefix(k):
        return (bisect_right(unit,k%h) if unit else sum(k//d for d in divisors(h)))%2
    n=0
    for B in words:
        r=N+B
        target=sum(2*pow(r,-1,q*d)>q*d for d in divisors(h))
        assert target%2==0
        for m in (1,q):
            assert all(prefix(i*m*h//B)==0 for i in range(B+1))
        if N>300000:continue
        low=[0]
        for j in range(1,h):
            low.append(low[-1]^((r*j//h)%2 if gcd(j,h)==1 else 0))
        high=0
        for k in range(N//2+1):
            if gcd(k,h)==1:
                high^=(r*k//N)%2
            # Take both sides of any interior crossing in this floor cell.
            # N and h are odd. The two samples are within 1/(2B) of endpoints.
            for num in (2*B*k+1,2*B*(k+1)-1):
                if num>=N*B:continue
                test=(num//(2*N)+num//(2*h)+num//(2*B*h))%2
                assert high^low[k%h]==test*prefix(k), (h,q,B,k,num,high,low[k%h],test,prefix(k))
                n+=1
    return n,len(words)


def model():
    h,q=31209,62417
    t=Fraction(22,61)
    assert isprime(q) and 2*h==q+1
    k=int(h*q*t)
    assert sum(gcd(i,h)==1 for i in range(1,1+k%h))%2==1
    assert int(4*t)!=int(4*((q*t)%1))
    assert int(2*t)%2!=(int(2*q*t)+int(q*t))%2


def negative_controls():
    # A partial final block with an odd shift changes the answer.
    h,q,K=15,31,16
    N=h*q
    r=N+2
    high=sum(r*j//N for j in range(1,K+1) if gcd(j,h)==1)
    low=sum(r*j//h for j in range(1,K%h+1) if gcd(j,h)==1)
    assert (high+low)%2==1 and (2*K//N+2*K//h)%2==0
    assert K//h==1 and sum(gcd(j,h)==1 for j in range(1,K+1))%2==1

    # A model of selected necessary tests only. It passes at B=2,4,8,16,
    # although the fourth digit differs. This tests the strict threshold.
    h,q=105,211
    N=h*q
    num,den=4,71
    m=h//3
    lam=Fraction(num,den)
    rho=min((q*lam)%2,2-(q*lam)%2)
    assert isprime(q) and 2*h+1==q and q%8==3 and weight(h)==4
    assert rho==Fraction(8,71) and int(8*lam)==int(8*rho)
    assert int(16*lam)!=int(16*rho)
    K=int(N*lam)
    assert sum(gcd(j,h)==1 for j in range(1,K%h+1))%2==1
    for B in (2,4,8,16):
        r=N+B
        high=sum(r*j//N for j in range(1,K+1) if gcd(j,h)==1)
        low=sum(r*j//h for j in range(1,K%h+1) if gcd(j,h)==1)
        assert (high+low)%2==sum(2*pow(r,-1,q*d)>q*d for d in divisors(h))%2==0
    def sine(i):
        return 1-2*(i*num//den%2)
    def cosine(i):
        return 1-2*((2*i*num+den)//(2*den)%2)
    assert gcd(2*N,den)==1
    assert cosine(2*h)==cosine(2*m)==1
    assert cosine(2*(h+1))==cosine(2)
    assert prod(sine(i) for i in divisors(h))==-1
    assert prod(cosine(i) for i in divisors(h))==1
    assert prod(sine(i) for i in divisors(N))==1
    assert int(h*lam)%3==2


if __name__=='__main__':
    negative_controls()
    boundary_audit()
    model()
    n=b=0
    for h in [15,21,33,35,39,51,55,65,77,85,105,165,195,231,255,273,385,455,
              3*257,3*5*7*11,3*5*7*11*13,3*5*7*11*13*17*19*23*29]:
        for q in [nextprime(h),nextprime(2*h),nextprime(3*h)]:
            a,c=audit(h,int(q))
            n+=a
            b+=c
    print('Integer floor samples:',n,'boundary and inverse tests:',b)
