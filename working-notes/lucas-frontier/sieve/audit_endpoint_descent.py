"""Exact small tests for endpoint-descent.md, Python 3 + SymPy."""
from sympy import primerange, divisors, isprime
from itertools import combinations
from math import prod

q=65537
a,b=65003,65011
assert all(isprime(t) for t in [a,b,q])
steps=[d%q for d in divisors(a*b)]
assert steps==[1,q-534,q-526,18736]
assert len({(s*d)%q for s in [-2,-1,1,2] for d in steps})==16
print(steps)
sets=words=0
for q in primerange(5,54):
    h=q//2
    for r in range(1,5):
        for primes in combinations(primerange(3,q),r):
            M=prod(primes)
            if q*M>400000:
                continue
            D=divisors(M)
            sets+=1
            # The condition at M allows just the first and last blocks.
            end=(q*M)//2
            ok=[]
            for k in [*range(M),*range(M*h,end+1)]:
                words+=1
                s=0
                for d in D:
                    v=(k//d)%q
                    if v not in (0,h,q-1):
                        break
                    s+=v==h
                else:
                    if not s%2:
                        ok.append(k)
            assert ok==[0,end],(q,M,ok)
print(sets,words)
