"""Check constants for sign-bound.md using only exact integer arithmetic."""
from fractions import Fraction
from math import prod

Q = 2**32
P = [0,1]
for _ in range(2,26):
    P.append(2*P[-1]+P[-2])
assert P[3:11]==[5,12,29,70,169,408,985,2378]
targets = [5,3,29,7,17,197,41]
known = {2}
for j,p in zip([3,4,5,6,8,9,10],targets):
    assert p not in known and all(p%i for i in range(2,p))
    a = P[j]
    for l in known:
        while a%l==0:
            a //= l
    assert a==p
    known.add(p)
M = 8*prod(targets)
A = prod(len({x*x%p for x in range(1,p)}) for p in targets)
assert (M,A)==(3344847240,1317120) and M<Q
# alpha^25 = P_24 + P_25 + sqrt(2) P_25.
gap = Q-P[24]-P[25]
assert gap>0 and gap*gap>2*P[25]**2
limit = Fraction(172,10**9)
assert Fraction(8*A,25*M*Q)<limit**2
lower = Fraction(29,35)-limit
assert lower>Fraction(82857125,10**8)
print("period",M,"allowed residues",A)
print("conditional density greater than",lower)
