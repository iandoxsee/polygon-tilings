"""Exact local certificates for both twists at index 32, via quartic/local.py."""
import sys
from pathlib import Path
from fractions import Fraction
from itertools import product

assert __debug__
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / "quartic"))
import local as L
from local import A

# Positive twist. The original test concludes x = -1/4.
L.check_row(16, 0, 5, 644)
a,b,c,d = L.a, L.b, L.c, L.d
T = L.T = 2*(1-c)
assert T*(a-1)*(b-1)*(d-1) == L.one
L.P = T*(b+d-2*a)
L.Q = T*T*(a-b)*(a-d)
L.M = 608
L.p = p = 5
L.m = m = 25
L.inv(T)
L.inv(L.Q*(L.P**2-4*L.Q))

points = [(T*(a-1), T), (A(5,6,-1,-2), A(15,21,-3,-7))]
for x,y in points:
    assert y*y == x*(x*x+L.P*x+L.Q)
v,w = (L.logP(*G) for G in points)
span = {(i*v+j*w)%p for i,j in product(range(p),repeat=2)}
assert len(span) == 25
assert all(any(((T*z*z)%p)[1:]) for z in span if z != L.zero)
sq = {}
for z in L.residues(p):
    sq.setdefault(z*z%p, []).append(z)
assert L.zero not in [(u+e)%p for e in (a,b,c,d) for u in range(p)]
survived = set()
disks = 0
for u in range(p):
    if not all((e-1)*(u+e)%p in sq for e in (a,b,c,d)):
        continue
    X = T*(u+a)%m
    rhs = X*(X*X+L.P*X+L.Q)
    assert rhs%p in sq
    for y0 in sq[rhs%p]:
        disks += 1
        Y = (y0+(rhs-y0*y0)*L.inv(2*y0))%m
        base = L.logP(X,Y)
        direction = (L.M*T*L.inv(2*Y))%p
        for j in range(p):
            if (base+j*direction)%p in span:
                survived.add((u+p*j,y0))
                assert direction not in span
        # Independent check on the slope of the local logarithm.
        X1 = (X+p*T)%m
        rhs1 = X1*(X1*X1+L.P*X1+L.Q)
        Y1 = (Y+(rhs1-Y*Y)*L.inv(2*Y))%m
        assert L.logP(X1,Y1) == (base+direction)%p
print("Negative twist", "logs", v,w, "disks", disks, "survivors", sorted(survived))
assert {x for x,y in survived} == {20,24}
survived = {(x,y) for x,y in survived if x in {-i*i%m for i in range(m)}}
assert survived == {((-1)%m, sign*T%p) for sign in (1,-1)}
print("Only x = -1 among negative squares, by the direction test.")
