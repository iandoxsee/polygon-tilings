"""Standalone Jacobi tests of all four rows. Python 3.10+, no imports from PS."""
from math import gcd, prod
from functools import lru_cache
from fractions import Fraction

if not __debug__:
    raise ValueError("Assertions required")

def A(j): return j if j%4==1 else -j
def chi(j): return 1 if j%8 in {1,7} else -1

@lru_cache(maxsize=2048)
def xp(j):
    if j==0: return 1,0
    if j<0:
        x,p=xp(-j)
        return (-x,p) if j%2 else (x,-p)
    x,p=xp(j//2)
    x,p=x*x+2*p*p,2*x*p
    return (x+2*p,x+p) if j%2 else (x,p)

def jacobi(x,m):
    assert m>0 and m%2
    x%=m
    s=1
    while x:
        k=(x&-x).bit_length()-1
        x>>=k
        if k%2: s*=chi(m)
        if x%4==m%4==3: s=-s
        x,m=m%x,x
    assert m==1
    return s

def sign(a,j,k):
    # W=(k,1) when a<=2, W=(k,2) otherwise.
    assert j%4==1
    x,p=xp(k)
    if a>=3:
        assert k%4==1
        return jacobi(1-x+2*chi(j)*(1+x)*xp(j<<(a-2))[1],p)
    assert k%8==0
    m=1+4*p*p
    i=2*p
    z=x*(1+i)%m
    y,t=xp(j)
    v=[2,0,j][a]
    return jacobi(y+2*x*t-pow(z,v%8,m),m)

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]

def twist():
    tests=0
    for q,r in [(17,8),(41,10),(73,36),(97,48),(137,17),(193,96),(241,40),(257,64),
                (281,140),(313,78),(521,65),(577,16),(641,320),(673,336),(769,384)]:
        assert q%8==1 and (q-1)%(2*r)==0
        assert all(q%d for d in range(2,q))
        assert xp(r)[1]%q==0 and all(xp(d)[1]%q for d in divs(r)[:-1])
        a=(r&-r).bit_length()-1
        m=r>>a
        n=prod(d for d in divs(m)[1:] if len(divs(d))==2)
        for b in range(1,3 if q in (17,41,73,137) else 2):
            w=m//n*q**(b-1)
            for t in range(1,100):
                k=8*A(w)*t if a<=2 else A(w*(2*t+1))
                if prod(sign(a,A(w*d),k) for d in divs(n*q))<0: break
            else: raise AssertionError((q,b))
            # Compare at both signed and unsigned test positions, with q|w also.
            for pos in ([1] if b>1 else [1,-1,2,-2]):
                k=8*A(w)*pos if a<=2 else A(w*(2*pos+1))
                for d in divs(n):
                    j=A(w*d)
                    assert sign(a,j,k)==sign(a,j,q*k)==sign(a,q*j,q*k)
                    tests+=1
            print("q",q,"r",r,"a",a,"b",b,"w",w,"first negative",t)
    print("Simultaneous signed comparisons",tests)

@lru_cache(maxsize=10000)
def ded(t,n):
    # Unrestricted sawtooth sum, valid at nonunit arguments.
    return Fraction(sum((2*x-n)*(2*(t*x%n)-n) for x in range(1,n) if (t*x)%n),4*n*n)

def mod4(x):
    return x.numerator*pow(x.denominator,-1,4)%4

def J(t,n):
    return n*(ded(t%n,n)-ded((t*pow(2,-1,n))%n,n))

def lifts():
    count=nonunit=opposite=negative=0
    for a,n,w in [(3,3,3),(4,5,5),(5,7,1),(3,15,3),(4,15,1),(3,17,1),(3,21,1),
                  (3,5,1),(4,3,1),(6,3,1),(7,3,1),(4,7,7)]:
        ds=divs(n)
        # n is prime or the product of two distinct primes.
        mu={d:1 if d==n or (d==1 and len(ds)==4) else -1 for d in ds}
        two=2**a
        for t in range(n):
            # One lift in each odd class modulo 2^a, paired with its opposite.
            pair_mod=two*16
            total=(2*t*pow(pair_mod,-1,n)%n)*pair_mod
            if total<=two*n: total+=n*pair_mod
            cert=1
            for c in range(1,two//2,2):
                b=c+two*((t-c)*pow(two,-1,n)%n)
                bp=total-b
                assert bp>0 and bp%n==t and bp%two==two-c
                cert*=prod(sign(a,A(w*d),A(w*h)) for d in ds for h in (b,bp))
                opposite+=1
            # Compare with the predicted second difference without assuming a square.
            second=mod4(sum(mu[d]*(J(t,d)-J(2*t,d))/d for d in ds))
            assert second in (0,2)
            assert cert==1-second,(a,n,w,t,cert,second)
            count+=1
            nonunit+=int(gcd(t,n)>1)
            negative+=int(cert==-1)
    print("Full lift identities",count,"including",nonunit,"nonunits and",negative,
          "negative results from",opposite,"opposite pairs")

def lower():
    count=0
    for m in range(3,64,2):
        e=int(chi(m)==-1)
        for t in range(m):
            if gcd(t,m)!=1: continue
            r=1-sign(0,A(m),8*t)
            s=1-sign(1,A(m),8*t)
            b=1-sign(2,A(m),8*t)*sign(2,A(m),-8*t)
            assert mod4(m*(ded(32*t,m)-ded(4*t,m)))==(r+e)%4
            assert mod4(J(32*t,m)+J(8*t,m)+Fraction(m*m-1,24)-e)==s
            assert mod4(m*(ded(16*t,m)-ded(4*t,m)))==b
            count+=1
    print("Exact unit tests of all three lower rows",count)
    extra=0
    for a in range(3):
        for m,w in [(15,3),(15,5),(21,7),(35,5),(45,9),(49,7),(75,5)]:
            for t in range(-12,13):
                def paired(m,k):
                    v=sign(a,A(m),k)
                    if a==2:v*=sign(a,A(m),-k)
                    return v
                assert paired(w*m,8*A(w)*t)==paired(m,8*t)
                extra+=1
    print("Lower repeated-factor scaling tests",extra)

def direct_high():
    count=neg=0
    for s in range(1,92,2):
        l=A(s)
        i,m=xp(l)
        assert (i*i+1)%m==0
        factor=jacobi(1-i,m)
        for a in (3,4,5,6,7):
            h=1<<(a-2)
            for u in range(1,46,2):
                j=A(u)
                t=(chi(j)*(-1)**(h//2)*h*j*pow(8,-1,s))%s
                assert (xp(8*t)[1]-chi(j)*xp(h*j)[1])%m==0
                F=sign(0,l,8*t)
                assert F==jacobi(1+2*i*xp(8*t)[1],m)
                assert sign(a,j,l)==factor*F
                count+=1
                neg+=int(factor<0)
    print("Single higher-power identities",count,"with",neg,"negative normalization factors")

if __name__=="__main__":
    twist()
    lower()
    lifts()
    direct_high()
