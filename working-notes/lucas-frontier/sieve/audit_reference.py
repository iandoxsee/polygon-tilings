"""Check projected rational reference cutoffs, using exact integer positions."""
from math import gcd, prod
from itertools import combinations
from sympy import primerange, n_order, primitive_root


def test(q,N,U,c):
    A=[0]*q
    for j in range(1,(N+c-1)//c):
        if gcd(j,N)==1:
            A[j%q]^=1
    B=[0]*q
    for z in range(1,q):
        B[z]=sum(A[z*u%q] for u in U)%2
    assert all(B[z]==B[q-z] for z in range(1,q)),(q,N,c)
    return int(any(A[z]!=A[q-z] for z in range(1,q)))


if __name__=='__main__':
    assert __debug__
    cases=extra=combined=0
    for q in primerange(7,70):
        W=(q-1)&(1-q)
        root=int(primitive_root(q))
        U=[pow(root,i,q) for i in range(0,q-1,W)]
        for size in (1,2,3):
            for primes in combinations(primerange(5,min(q,30)),size):
                orders=[int(n_order(p,q)) for p in primes]
                weights=[W//(o&-o) for o in orders]
                if 2*sum(weights)<W:
                    continue
                for factor in (1,3,4,primes[0]):
                    N=q*q*factor*prod(primes)
                    if N>180000:
                        continue
                    for c in (3,6):
                        cases+=1
                        combined+=int(2*max(weights)<W)
                        extra+=test(q,N,U,c)
    print('Projected cutoffs, originally uneven, multiple factors needed:',
          cases,extra,combined)
