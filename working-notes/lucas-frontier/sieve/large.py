"""Fixed examples. SymPy supplies only the input primes."""
from sympy import primerange, isprime
from compress import check
from math import lcm

for n in (3,12,32,64,100):
    f={p:10**100+2*i for i,p in enumerate(list(primerange(10**9,10**9+5000))[:n])}
    assert len(f)==n
    print(n,"primes, first successful bound in list",
          next((b for b in [33,65,101,155,219,309,501] if check(f,b)),None))

# Every test through 41 is blind at this repeated prime.
L=2*lcm(*range(3,42,2))
p=next(1+i*L for i in range(1,10000) if isprime(1+i*L))
print(p,"squared times 5 squared at bounds 41 and 115",
      check({5:2,p:2},41),check({5:2,p:2},115))
