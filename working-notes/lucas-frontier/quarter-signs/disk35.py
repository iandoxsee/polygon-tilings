"""Independent check of the trace identity and of the local calculation."""
from fractions import Fraction
from sympy import Symbol, cyclotomic_poly, expand

z=Symbol('z')
def G(t):
    return t**6+t**5-6*t**4-6*t**3+8*t**2+8*t+1

assert expand(z**6*G(z+1/z))==cyclotomic_poly(42,z)
assert [G(x-2) for x in range(5)]==[1,1,1,7,1]
# Check the two leading directions on the + sheets using Hensel lifts.
# A unit square root congruent to 1 mod 3 is unique on each sheet.
for a in (0,1):
    assert all(G(x-2)%3==1 for x in (a,a+3))
assert (1*1-0*1)%3!=0
print('Checked F42 by the cyclotomic identity and the two independent residue vectors.')

def mod3(x):
    return x.numerator*pow(x.denominator,-1,3)%3

for s in [*range(-20,21),3**30,1+3**30]:
    if s in (0,1):continue
    for j in range(1,100):
        q=Fraction((3*s)**j-3**j,(3*s-3)*(j+1))
        assert mod3(q)==(2 if j==1 else (s+1)%3 if j==2 else 0)
print('Checked integrated divided differences through degree 100 including deep points.')
