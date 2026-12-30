"""Compare cutoffs with identical test values, independent of a return bit."""
from itertools import combinations
from math import gcd, prod


def audit(primes):
    q = primes[-1]
    n = prod(primes)
    divs = [1]
    for p in primes[:-1]:
        divs += [p*d for d in divs]
    ms = [3]
    while ms[-1] < q:
        ms.append(3*ms[-1])
    us = [pow(2,-i,q) for i in range(q.bit_length())]
    masks = [[sum(((m*u*j//q-u*j//q)%2)<<i for i,u in enumerate(us))
              for j in range(q)] for m in ms]
    acc = [0]*len(ms)
    parity = 0
    seen = {}
    total = nonempty = 0
    for t in range(n//2+1):
        J,r = divmod(t,q)
        if gcd(t,n)==1:
            parity ^= 1
            for i in range(len(ms)):
                acc[i] ^= masks[i][r]
        d = min(r,q-1-r)
        k = next(i for i,m in enumerate(ms) if 2*d*m < q*(m-1))
        key = (J,r>q//2,k,parity,acc[k])
        for t0 in seen.setdefault(key,[]):
            lengths = [t//h-t0//h for h in divs]
            v = [x & -x for x in lengths if x]
            assert v.count(min(v))%2==0,(primes,t0,t,lengths)
            total += 1
            nonempty += t-t0 > 1
        seen[key].append(t)
    return n//2+1,total,nonempty


if __name__ == '__main__':
    primes = [p for p in range(3,120,2) if all(p%d for d in range(3,p,2))]
    for size,bound in [(2,120),(3,37),(4,19)]:
        rows = [audit(ps) for ps in combinations([p for p in primes if p<bound],size)]
        print(size,'primes, conductors, cutoffs, collisions, gaps > 1:',
              len(rows),*(sum(x) for x in zip(*rows)))
