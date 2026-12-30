"""Finite regression checks for symmetry.md. Python 3.10+, no dependencies.
Ian Doxsee used Astra 6.3 extensively. These checks do not prove limits.
"""
from math import gcd, isqrt
from itertools import combinations, product
from random import Random

assert __debug__
rng = Random(441352)
def prime(q):
    return all(q % i for i in range(2, isqrt(q)+1))

# Test the two directions on invariant words (not necessarily Lucas words).
pairs = stabilizers = 0
for q in range(5, 158, 2):
    if not prime(q):
        continue
    sizes = {}
    for j in range(1, q):
        lam2 = min(x*x+min(x*j%q,-x*j%q)**2 for x in range(1, q))
        sizes[j] = lam2
        if j*j%q == q-1:
            assert lam2 >= q
        y = [None]*q
        for x in range(q):
            z, bit = x, rng.randrange(2)
            while y[z] is None:
                y[z] = bit
                z = j*z%q
        D = [y[x]^y[(x+1)%q] for x in range(q)]
        s = pow(j,-1,q)
        for x in range(q):
            z = j*x%q
            assert D[x]^D[(x+s)%q] == D[z]^D[(z+j)%q]
            assert y[x]^y[(x+s)%q] == D[z]
            if D[x] == D[(x+s)%q]:
                assert D[z] == D[(z+j)%q]
            pairs += 1
    for j in range(2, q-1):
        if gcd(j, q) == 1:
            group = {pow(j,e,q) for e in range(q-1)}
            assert 4*max(sizes[v] for v in group)**3 >= q*q
            stabilizers += 1

# Arbitrary equality patterns for the large primes. A class kills a subset
# of surviving translates. All large primes also allow no deletions.
def states(classes, n, cap):
    start = (1<<n)-1
    seen = {start: 0}
    for row in classes:
        out = dict(seen)
        for mask,cost in seen.items():
            if cost < cap:
                for block in row:
                    rem = mask & ~block
                    out[rem] = min(cost+1, out.get(rem, cap+1))
        seen = out
    return {v.bit_count()%2 for v in seen}
patterns = 0
for n in range(1,9):
    for _ in range(400):
        rows = []
        for p in range(rng.randint(3,10)):
            k = rng.randint(1,n)
            row = [0]*k
            for i in range(n):
                row[rng.randrange(k)] |= 1<<i
            rows.append(row)
        assert states(rows,n,len(rows)) == states(rows,n,2 if n<=4 else 3)
        patterns += 1
# All eight triples need three deletions, exhibiting sharpness of the lemma.
rows = [[sum(1<<i for i in range(8) if (i>>r)&1 == b) for b in (0,1)] for r in range(3)]
assert states(rows,8,2) == {0} and states(rows,8,3) == {0,1}

# Check all binary cyclic words through length 16 under inversion.
checked = 0
for d in range(1,17):
    m = d & -d
    odd = d//m
    if not any((2**i+1)%odd == 0 for i in range(odd+1)):
        continue
    full = (1<<d)-1
    for word in range(1<<d):
        def rot(i):
            return ((word<<i)|(word>>(d-i))) & full
        if all((word & rot(i)).bit_count()%2 == d%2 for i in range(d)):
            assert (word == full if d%2 else word == rot(d//2))
        checked += 1

# Check the short-cell shape for actual prefix lists and both signs.
cells = 0
for a in (5,7,15,21,35):
    for q in range(4*a-1,20*a+2,2*a):
        for Q in (q,q+2):
            if not prime(Q):
                continue
            for h in (a,3*a if a%3==0 else a):
                for l in (0,h*Q//6,h*Q//3):
                    for k in range(0,h*Q//2+1,max(1,h//2)):
                        def bounds(x):
                            return tuple((-( (v+x)//Q ), (v-x)//Q) for v in (k,l))
                        cuts = [1]+[x for x in (k%Q+1,Q-k%Q,l%Q+1,Q-l%Q) if 1<x<=(Q-1)//2]+[(Q+1)//2]
                        cuts = sorted(set(cuts))
                        short = [(x,y) for x,y in zip(cuts,cuts[1:]) if y-x<Q/20]
                        assert len(short)<=1
                        for x,y in short:
                            assert all(min(6*t%Q,-6*t%Q)<=6*(y-x+1) for t in (x,y-1))
                            b = x if x>1 else y
                            assert sum(abs(i-j) for l1,l2 in zip(bounds(b-1),bounds(b)) for i,j in zip(l1,l2))==1
                        cells += 1
print("mixed differences",pairs,"subgroups",stabilizers,"patterns",patterns,"cyclic words",checked,"cutoffs",cells)
