"""Finite local checks for tower-subgroup.md. Python 3.10+ and SymPy.

The analytic use of the large sieve and prime equidistribution is on paper.
The direct tests compute terms by binary powering, without reducing the
subscript modulo the test prime or using the normalized sign formula.
"""
from collections import Counter
from math import factorial, gcd, prod
from sympy import isprime, jacobi_symbol, primerange


def sequence(A,Q,bound):
    w=[0,1]
    for j in range(2,bound+1):
        w.append((A if j%2 else 1)*w[-1]-Q*w[-2])
    return w


def odd_term(A,Q,n,m):
    """(W_(2k+3), W_(2k+1)) from the companion matrix at k."""
    assert n>0 and n%2
    k=n//2
    a,b,c,d=A-2*Q,-Q*Q,1,0
    x,y=A-Q,1
    while k:
        if k%2:
            x,y=(a*x+b*y)%m,(c*x+d*y)%m
        a,b,c,d=[e%m for e in (a*a+b*c,b*(a+d),c*(a+d),c*b+d*d)]
        k//=2
    return y%m


def prime_reps(d,w,A,Q):
    """One prime in every nonzero class mod d with fixed class w mod 4."""
    out={}
    for p in primerange(5,10**5):
        if p%4==w and p!=d and A*Q*(A-4*Q)%p:
            out.setdefault(p%d,p)
        if len(out)==d-1:
            return out
    raise AssertionError((A,Q,d,w))


def test(A,Q,ct):
    W=sequence(A,Q,6*47)
    for d in primerange(5,48):
        M=abs(W[d])
        if M%4!=3:
            continue
        ct["usable"]+=1
        ct["composite modulus"]+=int(not isprime(M))
        assert gcd(M,Q)==1
        qc=int(jacobi_symbol(Q,M))
        F={}
        for r in range(1,d):
            j=r+d*(r%2==0)
            normalized=[]
            for n in (j,j+2*d,j+4*d):
                assert gcd(W[n],M)==1
                assert odd_term(A,Q,n,M)==W[n]%M
                normalized.append(W[n]*pow(Q,-(n//2),M)%M)
            assert len(set(normalized))==1
            F[r]=int(jacobi_symbol(normalized[0],M))
        for r in range(1,(d+1)//2):
            assert F[r]==-F[d-r] and abs(F[r])==1
            ct["opposite lifts"]+=1
        for w in (1,3):
            reps=prime_reps(d,w,A,Q)
            cor=qc**(w//2)
            for a in range(1,d):
                signs={r:cor*F[pow(r,a,d)]*F[pow(r,a-1,d)] for r in F}
                for r in range(1,(d+1)//2):
                    assert signs[r]==-signs[d-r]
                    ct["opposite edges"]+=1
                for L in sorted({2,4,6,12,d-1}):
                    vals=[signs[r] for r in F if pow(r,L,d)==1]
                    assert sum(vals)==0 and len(vals)==gcd(L,d-1)
                    ct["subgroups"]+=1
            for r,p in reps.items():
                for a in (1,2,3,d+1):
                    s=cor*F[pow(r,a,d)]*F[pow(r,a-1,d)]
                    num=odd_term(A,Q,p**a,M)
                    den=odd_term(A,Q,p**(a-1),M)
                    assert int(jacobi_symbol(num*pow(den,-1,M),M))==s
                    ct["direct quotient"]+=1
                    ct["correction needed"]+=int(cor==-1)


def shared_period():
    # A small illustrative instance, not a test of the asymptotic constants.
    Y,H=1000,60
    L=factorial(H)
    W=sequence(1,2,Y)
    D=[d for d in primerange(Y//2+1,Y+1) if abs(W[d])%4==3 and L%(d-1)==0]
    assert len(D)>=4
    # For X = Y^8 the denominator includes every product of 4 test primes.
    from itertools import combinations
    terms=[prod(t) for t in combinations(D,4)]
    assert len(set(terms))==len(terms) and all(t*t<=Y**8 for t in terms)
    print("Shared period example, primes and products of four:",len(D),len(terms))


if __name__=="__main__":
    assert __debug__
    ct=Counter()
    for A,Q in [(1,2),(1,4),(4,5),(9,7),(2,5),(3,4),(5,6),(7,3),
                (2,7),(3,8),(5,11),(11,4)]:
        assert 0<A<4*Q and gcd(A,Q)==1 and Q>1
        test(A,Q,ct)
    for k,v in sorted(ct.items()):
        print(k,v)
    shared_period()
