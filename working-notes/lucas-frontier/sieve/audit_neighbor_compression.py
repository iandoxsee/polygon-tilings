"""Independent finite checks for neighbor-compression.md. Requires SymPy."""
from math import gcd
from sympy import isprime, primerange, divisors, totient, factorint, mobius

def parity(L, primes):
    if L <= 2:
        return False
    S = {1}
    for p in primes:
        if gcd(p,L) == 1:
            S ^= {min(p*x%L, -p*x%L) for x in S}
    return bool(S)

def example():
    q,Q=112031,3202
    assert isprime(q) and (q+1)%144==0
    a,b=0,1
    for _ in range(1,72):
        assert b
        a,b=b,(b-Q*a)%q
    assert b==0
    old,new=[],[]
    for ell in primerange(3,q):
        if pow(ell,(q-1)//2,q)==1:
            continue
        if all(not parity(L,[2,3,q]) for L in (ell-1,ell+1)):
            old.append(ell)
        if all((q-1)%(L//gcd(L,12))==0 or (q+1)%(L//gcd(L,12))==0
               for L in (ell-1,ell+1)) and all(L%72 for L in (ell-1,ell+1)):
            new.append(ell)
    print("Detecting nonresidues in relaxed old product and shorter singleton tests:",old,new)
    assert not old and {19,31}<=set(new)

def obstruction():
    checks=0
    for h in (3,5,6,10,15,21,30,42,105):
        for D in range(h*h+h+1,h*h+h+16):
            for q in range(1,D):
                if gcd(q,D)!=1: continue
                assert (not parity(D,[*factorint(h),q]))==(q in (1,D-1))
                checks+=1
    print("Divisor permutation checks:",checks)

def trace():
    # Evaluate R_n in the prime field by the defining cyclotomic polynomial.
    checks=0
    for H in (18,25,27,36,45,72,100):
        t=H
        for p in factorint(H): t//=p
        for q in (47,59,71,73):
            n=H*q
            for ell in primerange(3,q):
                if H%ell==0 or any(L%H==0 for L in (ell-1,ell+1)): continue
                if not all(any((q-i)%(L//gcd(L,t))==0 for i in (-1,1))
                           for L in (ell-1,ell+1)):continue
                if all(any((q-i)%L==0 for i in (-1,1)) for L in (ell-1,ell+1)):continue
                # Recover Phi_n via its power series through degree phi(n).
                d=int(totient(n))
                poly=[1]+[0]*d
                for r in divisors(n):
                    mu=int(mobius(n//r))
                    if mu==0: continue
                    for j in (range(d,r-1,-1) if mu==1 else range(r,d+1)):
                        poly[j]=(poly[j]-mu*poly[j-r])%ell
                k=d//2
                for x in range(ell):
                    a,b=2,x
                    y=poly[k]
                    for j in range(1,k+1):
                        y+=b*poly[k+j]
                        a,b=b,(x*b-a)%ell
                    assert y%ell==1
                    checks+=1
    print("Trace values with genuinely shortened tests:",checks)
    assert checks

if __name__=="__main__":
    example()
    obstruction()
    trace()

def two_adic():
    # Direct mod-eight evaluation by centered cyclotomic polynomials.
    total=0
    for H in range(13,51):
        if H&(H-1)==0:continue
        for q in (13,17,19):
            if H%q==0:continue
            for b in (1,2):
                n=H*q**b
                d=int(totient(n))
                poly=[1]+[0]*d
                for r in divisors(n):
                    mu=int(mobius(n//r))
                    if mu==0:continue
                    for j in (range(d,r-1,-1) if mu==1 else range(r,d+1)):
                        poly[j]=(poly[j]-mu*poly[j-r])%8
                for x in (1,3,5,7):
                    u,v=2,x
                    y=poly[d//2]
                    for j in range(1,d//2+1):
                        y+=v*poly[d//2+j]
                        u,v=v,(x*v-u)%8
                    assert y%8==1
                    total+=1
    print("Direct odd-argument congruences at two:",total)

if __name__=="__main__":
    two_adic()
