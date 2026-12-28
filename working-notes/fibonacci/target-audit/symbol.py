"""Test the reciprocity comparison *before* assuming a square ideal.
Python 3.10+, standard library. Run beside target.py with assertions enabled.
"""
from math import gcd
from functools import cache
from collections import Counter
from target import matrix, mobius_factor, factors, primes, square
if not __debug__:
    raise RuntimeError("Assertions are required")

def jacobi(x,n):
    assert n>0 and n%2
    a,sgn=x%n,1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):
                sgn=-sgn
        if a%4==n%4==3:
            sgn=-sgn
        a,n=n%a,a
    assert n==1
    return sgn

@cache
def units(m):
    return [u for u in range(1,2*m,2) if gcd(m,u)==1]

@cache
def middle(m):
    return [j for j in range(m//6+1,m//2+1) if gcd(j,m)==1]

@cache
def J(m,h):
    return sum(j*h//m for j in middle(m))%2

def parity(m,h,u):
    return J(m,h%(2*m))^J(m,h*u%(2*m))

def run(P,C,m,a,exhaust,counts):
    n=(2**a)*m
    A=mobius_factor(lambda j:matrix(P,-C,j)[0],n)
    if a==0:
        b,v=P*P+2*C,C
    elif a==1:
        b,v=P*P+2*C,-C
    else:
        r=2**(a-1)
        v=C**r
        b=matrix(P,-C,r)[1]**2-2*v
    assert A%2 and A>0 and b%4==3 and v%2 and gcd(v,A)==1
    # The residue of zeta + zeta^{-1} in the cyclic quotient by B=b+v*xi.
    t=(-b*pow(v,-1,A))%A
    V=[2%A,t]
    for j in range(2,m+2):
        V.append((t*V[-1]-V[-2])%A)
    assert V[m]==2%A and V[m+1]==t
    def E(h,u):
        return (1+sum(V[(h*j)%m] for j in range(1,(u+1)//2)))%A
    full=units(m)
    ys=full if exhaust else sorted(set(full[:4]+full[-4:]))
    xs=range(1,2*m,2) if exhaust else sorted({1,3,5,m-2,2*m-1,*primes(m)})
    second=v%4==3
    q=max(primes(m))
    d=m
    while d%q==0:
        d//=q
    for h in xs:
        if h%m==0:
            continue
        for u in ys:
            z=E(h,u)
            # sigma^{-1} sends h to h/2 modulo m.
            w=E(h*((m+1)//2),u)
            lhs=(-1)**parity(m,h,u)
            rhs=jacobi(z*w if second else z,A)
            assert lhs==rhs,(P,C,m,a,h,u,A,z,w,lhs,rhs)
            counts['both B factors' if second else 'single B factor']+=1
            counts['negative symbol']+=int(lhs==-1)
            counts['nonunit h']+=int(gcd(h,m)>1)
            counts['negative C']+=int(C<0)
            counts['index prime in norm']+=int(A%q==0)
            if second and jacobi(z,A)!=lhs:
                counts['deleting conjugate reverses prediction']+=1
            if A<100000 and exhaust:
                # Euler's criterion at every prime, independent of binary reciprocity.
                def local(x):
                    sign=1
                    for p,e in small_factors(A):
                        assert x%p
                        if e%2 and pow(x,(p-1)//2,p)!=1:
                            sign=-sign
                    return sign
                assert local(z*w if second else z)==lhs
                counts['small norm prime-by-prime checks']+=1
            if square(A) or (A%q==0 and square(A//q)):
                e=int(not second and not square(A))
                assert parity(m,h,u)==e*int(h%d==0)*int(jacobi(u,q)<0)
                counts['actual square or q times square']+=1
    counts['instances']+=1

@cache
def small_factors(x):
    return list(factors(x))

def law_checks():
    # Exhaust both choices of the bit, all nonzero h and all unit multipliers.
    survivors=[]
    total=0
    for m in range(5,202,2):
        q=max(primes(m)); d=m
        while d%q==0:
            d//=q
        good={0,1}
        squares={a*a%q for a in range(1,q)}
        for h in range(1,2*m,2):
            if h==m:
                continue
            for u in units(m):
                bit=parity(m,h,u)
                right=int(h%d==0 and u%q not in squares)
                good={e for e in good if bit==e*right}
                total+=1
        survivors.extend((m,e) for e in good)
    assert survivors==[(5,1)]
    print('Sign tests over all odd m from 5 through 201:',total,'pairs. Survivors:',survivors)

if __name__=='__main__':
    law_checks()
    counts=Counter()
    for P,C in [(1,1),(1,3),(3,1),(3,-1),(5,-3),(5,7),(7,-11),(9,-19)]:
        assert gcd(P,C)==1 and P%2 and C%2 and P*P+4*C>0
        for m in list(range(5,42,2))+[45,63,75,81,99,105,165,225,315,385,945,1155]:
            for a in (0,1,2,3):
                run(P,C,m,a,m<=41,counts)
    for k in sorted(counts):
        print(k,counts[k])
    assert counts['deleting conjugate reverses prediction']>0
