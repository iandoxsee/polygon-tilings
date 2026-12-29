"""Elementary checks for the moving-prime draft. Python 3.9+."""
from fractions import Fraction as F
from math import gcd
from itertools import product


def valuation2(n):
    assert n > 0
    return (n & -n).bit_length()-1


assert __debug__
for m in range(3, 14):
    mod = 2**m
    assert {x*x % mod for x in range(1, mod, 2)} == set(range(1, mod, 8))

tests = 0
for v, j, extra, w in product(range(31), range(1, 11), range(7), range(10)):
    # In a cyclic group, a non-2^j-th power has generator exponent
    # with valuation w<j. Only the 2-part enters the argument.
    if w >= j:
        continue
    order = 2**(v+1+j+extra)
    M = 2**v * 3**5 * 5**3
    B = (2 if v else 1)*3*5
    for p in (7, 11, 13):
        G2exp = 2**w * (M//B)*p*2
        new = order//gcd(order, G2exp)
        assert B % new != 0 and valuation2(new) > valuation2(B)
        tests += 1

for i in range(1, 100):
    sigma = F(11,111)*F(i,100)
    theta = (sigma/F(11,100)+1-sigma)/2
    assert theta*F(11,100) > sigma
    assert F(61,100)*theta > sigma
    assert theta < 1-sigma
print("Dyadic square subgroups:", 11)
print("Order checks:", tests)
print("Scale margins:", 99)
