"""Audit the geometry underlying (1) and (2) in projected-quarters.md.

Use exact integer comparisons and retain all mixed discrepancies. These
are artificial cutoffs, independent of an assumption of a missing witness.
"""
from math import gcd
from random import Random

def mag(x, b):
    return min(x%b, -x%b)

def strict(a,b,y,M,r):
    k=(b-a*y)*pow(M,-1,2*b)
    return int(4*mag(k,2*b)<r*b)

def odd(a,b,y,M,r):
    k=-a*y*pow(M,-1,2*b)
    return int(4*mag(k,2*b)<r*b)

def signed(a,b,y,U,Z):
    # signed w with a*w == b*y (mod U), |w|<=Z, w odd
    k=(a-b*y)*pow(U,-1,2*a)%(2*a)
    def end(z):
        return (a*z-b*y-k*U)//(2*a*U)
    return end(Z)-end(-Z-1)

def check():
    rng=Random(19872)
    U=1000000000000000003
    counts=[0,0,0]
    for A in [1,3,5,7,15,21,35,105]:
        g=8*A
        M=A*U
        for r in [1,3]:
            Z=r*M//4
            for i in range(3):
                c=g*4**i
                for _ in range(200):
                    t=1+g*rng.randrange(4*4**i,20*4**i)
                    y=rng.randrange(1,10**5,2)
                    if gcd(y,M)!=1 or gcd(t*(t-2*c)*(t+2*c)*c,U)!=1:
                        continue
                    assert odd(c,t,y,M,r)==strict(t+c,t,y,M,r)
                    assert odd(c,t+c,y,M,r)==strict(t,t+c,y,M,r)
                    assert odd(c,t,y,M,r)^strict(c,t,y,M,r)^1 == (
                        strict(t+2*c,2*t,y,M,r)^strict(t-2*c,2*t,y,M,r))
                    for b in [t+2*c,t-2*c]:
                        assert strict(2*t,b,y,M,r)==strict(4*c,b,y,M,r)
                    counts[0]+=1
                    expected=forward=reverse=0
                    for e in range(1,A+1):
                        if A%e:
                            continue
                        f=signed(t,e*c//A,y,U,Z*e//A)
                        a=c*A//e
                        rev=signed(a,t,y,U,Z*e//A)
                        assert rev==signed(a,t+2*a,y,U,Z*e//A)
                        bit=(strict(e*c,t,y,M,r) if e%8 in (1,7)
                             else 1-odd(e*c,t,y,M,r))
                        assert f%2==bit
                        counts[1]+=1
                        expected^=bit
                        mu=(-1)**sum((A//e)%p==0 for p in [3,5,7])
                        forward+=mu*f
                        reverse+=mu*rev
                    for a,b,res in [(t,c,forward),(c,t,reverse)]:
                        # Direct enumeration above the one hit modulo U.
                        w=b*y*pow(a,-1,U)%U
                        direct=sum(gcd(w+j*U,2*A)==1 and abs(w+j*U)<=Z
                                   for j in range(-A-1,A+2))
                        assert res==direct
                        counts[2]+=1
                    assert expected==forward%2
    print("Fold rows, divisor terms, direct projection counts:",*counts)
if __name__=="__main__":
    check()
