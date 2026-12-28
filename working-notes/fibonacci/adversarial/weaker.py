"""An abstract countermodel to omitting (4) from the local deduction of (5).
Here J is the zero function, so (1) holds with epsilon=0.
H is an artificial bit on pairs. It is not an arithmetic sawtooth sum."""
from math import gcd
L = 105
units = [u for u in range(L) if gcd(u,L)==1]
support = [(1,d) for d in (30,45,60,75,42,63,31,22,83,74)]
support += [(91,15),(85,21),(21,85),(21,1),(21,64),(15,91),(15,1),
            (15,16),(15,61),(15,76)]
S = {(u*c % L, u*d % L) for c,d in support for u in units}
def H(c,d):
    return (c % L,d % L) in S
for c in range(L):
    assert not H(c,0) and not H(0,c) and not H(c,c)
    if c % 3: assert not H(c,3)
    for d in range(L):
        assert H(c,d) == H(-c,d) == H(c,-d) == H(2*d,c)
        assert H(c,d)^H(d,c)^H(c-d,d)^H(c-d,c)==0
        if c%3 and not d%3 and gcd(d,35)==1: assert not H(c,d)
assert H(1,31) # (5) fails even on a pair of units
assert H(1,30) != H(85,6) # (4) fails at p=5, c'=85 ≡1 mod 21
print("All 105² ordered pairs tested. Abstract (5) fails at (1,31) when (4) is omitted.")
