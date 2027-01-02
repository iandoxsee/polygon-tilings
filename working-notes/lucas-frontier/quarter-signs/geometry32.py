"""Check the four-multiplier construction with exact integer arithmetic."""
from fractions import Fraction as F
from math import gcd, isqrt, prod, ceil
from random import Random
from sympy import primerange

def next_unit(x,n):
    while gcd(x,n)!=1:
        x+=1
    return x

def check(n,M,G,q,d,rng):
    g=gcd(12,n)
    K=n//g
    K1=n//gcd(12*M,n)
    assert K%K1==0 and M*M<=n and K1>2000*d
    Z=10**8*G*G
    while any(u*(K//K1)%q==0 for u in range(1,5)):
        q-=1
    assert 10**11*G*G<q<=10000*d*G
    c=next_unit(rng.randrange(1,q//3),q)
    a=next_unit(c*K//q,n)
    v=q*a-c*K
    assert abs(v)<=10000*d*G and 0<a<a+d<n//2
    y,u=min((a*u%K1,u) for u in range(-4,5) if u)
    assert 1000*Z*d < y*q and 5*y<=K1
    k=ceil(F(2*Z*K1,q*y))
    shift=12*M//gcd(12*M,n)
    delta=24*M*(k*u*pow(shift,-1,K1)%K1)
    Y=delta*a%(2*n)
    assert F(Y,2*n)==F(k*y,K1) and 10*d*abs(k*u)<K1
    h=gcd(24*c,2*g*q)
    z=Z//10+((-c-Z//10)%h)
    while gcd(gcd(q,n),z*(z-c*delta))!=1 and z<=Z:
        z+=h
    assert z<=Z
    step=24*(2*g*q//h)
    r0=1+24*(((-c-z)//h)*pow(24*c//h,-1,step//24)%(step//24))
    assert (c*r0+z)%(2*g*q)==0
    start=F(25*z*d-2*g*v,2*g*q)
    stop=F(50*z*d-2*g*v,2*g*q)
    j=next_unit(a+int((start+stop)/2),n)-a
    assert 1<start<j-1 and j+1<stop<d-1
    # Invert J(X) at each end of the two desired windows.
    for m in (j,j+1):
        left=F(m)-F(1,2) if m==j else F(m)-F(3,4)
        right=left+F(1,4)
        rmin=F(n*z,g)/(q*right+v)
        rmax=F(n*z,g)/(q*left+v)
        r=r0+step*(1+(rmin-r0)//step)
        while gcd(r*(r+delta),n)>1 and r<rmax:
            r+=step
        assert rmin<r<rmax and r%24==1
        # Independent test of the integer obligations in GeoPhase32.
        s=r+delta
        C=(-r*a)%(2*n)
        assert r*(m-1)<C<=r*m and C<n and r*d<n
        assert (s*a+C)%(2*n)==Y and C<=Y and Y-C+s%(2*n)*d<n
        for i in (0,1,j-1,j,j+1,d-1,d):
            assert (r*(a+i)%(2*n)>n)==(i<m)
            assert 0<s*(a+i)%(2*n)<n
    return k>1

def small():
    tests=0
    for n in range(31,91):
        for a in range(1,n//2):
            for r in range(1,n):
                C=(-r*a)%(2*n)
                d=min((n-1)//r,n//2-a)
                if not 0<C<=r*d:
                    continue
                m=(C+r-1)//r
                for i in range(d+1):
                    assert (n<r*(a+i)%(2*n))==(i<m)
                    tests+=1
    return tests

if __name__=='__main__':
    rng=Random(831442)
    pool=list(primerange(2,200))
    count=scaled=0
    # Vary the index and the auxiliary divisor independently of the
    # arithmetic correction law. The proof needs only M|n and M<=sqrt(n)+1.
    for _ in range(200):
        primes=rng.sample(pool,rng.randrange(1,13))
        G=16**len(primes)+1
        base=prod(primes)
        e=1
        while base**e < 10**42*G**8:
            e+=1
        n=base**(2*e)
        root=isqrt(n)
        D=root//(10**17*G**4)
        M=rng.choice([1,root,prod(p**rng.randint(0,e) for p in primes)])
        d=rng.randint(D//2,D)
        for q in (10**11*G*G+200, d, 20*d*G):
            scaled+=check(n,M,G,q,d,rng)
            count+=1
    print(small(),'small phase checks;',count,'exact bracketing constructions;',scaled,'scaled shifts')

