"""Test the necessary equation (1) without generating the block candidates."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

primes = [p for p in range(5, 200, 2) if all(p % d for d in range(2, isqrt(p)+1))]
pairs = prefixes = 0
for i,p in enumerate(primes):
    if p % 8 not in (3,5):
        continue
    for q in primes[i+1:]:
        pairs += 1
        n = p*q
        X = [x for x in range(1,q,2) if x % p]
        live = set(range(1,len(X)+1))
        prefixes += len(live)
        for r in range(1,n):
            if r % p == 0 or r % q == 0:
                continue
            bit = 0
            for j,x in enumerate(X,1):
                bit ^= (r*x//n + r//p) % 2
                if bit or (j%2 and (q%4 != 3 or q%p not in (1,p-1))):
                    live.discard(j)
            if not live:
                break
        assert not live, (p,q,live)
print(pairs, "pairs,", prefixes, "upper prefixes checked")
