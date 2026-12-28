"""Reproducible target audit. Python 3.10+, standard library, no primality oracle.
Use python3 target.py. The large tests use gcd and integer square roots, not factoring.
"""
from functools import cache
from math import gcd, isqrt, prod
from collections import Counter

if not __debug__:
    raise RuntimeError("This test requires assertions")

def square(x):
    return isqrt(x)**2 == x

def strip(x, base):
    assert x > 0 and base > 0
    while (g := gcd(x, base)) != 1:
        x //= g
    return x

def factors(n):
    assert n > 0
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 1
    if n > 1:
        yield n, 1

@cache
def primes(n):
    return tuple(p for p,_ in factors(n))

# Standard convention X^2 - P X + Q. Return U_n and V_n via a matrix power.
def matrix(P,Q,n):
    def mul(A,B):
        a,b,c,d = A
        e,f,g,h = B
        return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    R,A = (1,0,0,1),(P,-Q,1,0)
    while n:
        if n%2:
            R = mul(R,A)
        A = mul(A,A)
        n //= 2
    return R[2],R[0]+R[3]

# Build Phi_n from X^n-1 by exact polynomial division, then pair opposite terms.
@cache
def poly(n):
    a = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:
            continue
        b = poly(d)
        q = [0]*(len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            q[i] = a[i+len(b)-1]
            for j,v in enumerate(b):
                a[i+j] -= q[i]*v
        assert not any(a)
        a = q
    return tuple(a)

def cyclo(P,C,n):
    a = poly(n)
    h = len(a)//2
    assert a == a[::-1] and len(a)==2*h+1
    return a[h]*(-C)**h + sum(a[h+j]*(-C)**(h-j)*matrix(P,-C,2*j)[1]
                                for j in range(1,h+1) if a[h+j])

def mobius_factor(U,n):
    # Inclusion-exclusion on the prime divisors of the index only.
    pairs = [(n,1)]
    for p in primes(n):
        pairs += [(d//p,-s) for d,s in pairs]
    num = prod(U(d) for d,s in pairs if s==1)
    den = prod(U(d) for d,s in pairs if s==-1)
    assert num%den == 0
    return num//den

def test(P,C,limit,stats):
    D = P*P+4*C
    assert P>0 and D>0 and P%2 and C%2 and gcd(P,C)==1
    stats['parameter pairs'] += 1
    hist = [0,1]
    prior = D
    for n in range(2,limit+1):
        x = P*hist[-1]+C*hist[-2]
        assert x > 0
        hist.append(x)
        if n>=3:
            R = strip(x,prior)
            M = matrix(P,-C,n)[0]
            assert M==x
            blockers = D*prod(matrix(P,-C,n//p)[0] for p in primes(n))
            T = strip(M,blockers)
            A = cyclo(P,C,n)
            assert A == mobius_factor(hist.__getitem__,n)
            assert R==T==strip(A,n), (P,C,n)
            if x<=10**8:
                # Literal first occurrence and exact exponents by trial division.
                eligible = [(p,e) for p,e in factors(x)
                            if D%p and all(v%p for v in hist[1:n])]
                assert prod(p**e for p,e in eligible)==R
                assert any(e%2 for p,e in eligible)==(not square(R))
                stats['trial division cross-checks'] += 1
            if n>=13:
                stats['indices at least 13'] += 1
                assert not square(R), (P,C,n,'strict witness missing')
                m=n
                while m%2==0:
                    m//=2
                if m>3:
                    q=max(primes(m))
                    assert not square(A) and not (A%q==0 and square(A//q))
                    if A%q==0:
                        stats['largest odd index prime divides A'] += 1
                        s=n
                        while s%q==0:
                            s//=q
                        assert (q-1)%s==0 or (q+1)%s==0
                if C<0:
                    stats['negative C at index at least 13'] += 1
                assert D%8==5 and not square(D)
            else:
                stats['indices 3 through 12'] += 1
                if square(R):
                    stats[f'failure below cutoff at {n}'] += 1
            if square(R) != square(x//gcd(x,prior)):
                stats['single gcd changed the square decision'] += 1
            if R != x//gcd(x,prior):
                stats['single gcd gave wrong primitive part'] += 1
        prior *= x

def boundary():
    for P,C,n in [(1,1,5),(1,1,6),(1,1,12),(1,1,13),(2,1,30)]:
        v = [matrix(P,-C,i)[0] for i in range(1,n+1)]
        z = strip(v[-1],prod(v[:-1]))
        print(f'P={P}, C={C}, n={n}, term={v[-1]}, first-only={z}, strict={strip(z,P*P+4*C)}')
    assert matrix(2,-1,30)[0] == 107578520350
    assert strip(107578520350,8*prod(matrix(2,-1,i)[0] for i in range(1,30)))==31**2
    assert strip(12,2)==3 and 12//gcd(12,2)==6
    assert strip(8,2)==1 and 8//gcd(8,2)==4
    for P,C,n,p,e in [(31,29,18,17,3),(1,21,14,13,2),(1,21,14,421,1)]:
        x=matrix(P,-C,n)[0]
        assert x%p**e==0 and x%p**(e+1)!=0
        assert (P*P+4*C)%p and all(matrix(P,-C,i)[0]%p for i in range(1,n))
        print(f'P={P}, C={C}, n={n}, primitive prime {p} has exact exponent {e}')
    # Exhaust all subsets independently, without invoking a prime-witness argument.
    values=[1]
    for n in range(1,21):
        f=matrix(1,-1,n)[0]
        values += [v*f for v in values]
    actual={i for i,v in enumerate(values) if square(v)}
    expected={0}
    for mask in [1,2,4+32,2048]:
        expected |= {x+mask for x in expected}
    assert actual==expected
    print('Square Fibonacci subsets of 1..20:',len(actual),'of',len(values))

def sparse():
    tests=[2**12,3**8,2**6*3**4,5**6,3*5**5,3**3*5**2*7,
           2**3*3**2*5**2*7*11,5*7*11*13*17,2*3*5*7*11*13*17]
    for P,C in [(1,1),(1,3),(3,-1),(5,-3),(7,-11)]:
        for n in tests:
            U=cache(lambda i: matrix(P,-C,i)[0])
            A=mobius_factor(U,n)
            R=strip(U(n),(P*P+4*C)*prod(U(n//q) for q in primes(n)))
            assert strip(A,n)==R and not square(R)
    print('Additional sparse comparisons:',5*len(tests),'maximum index',max(tests))

if __name__=='__main__':
    boundary()
    stats=Counter()
    for P in range(1,40,2):
        for C in range(-49,50,2):
            if P*P+4*C>0 and gcd(P,C)==1:
                test(P,C,96,stats)
    for key in sorted(stats):
        print(key,stats[key])
    sparse()
