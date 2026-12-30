"""Finite calculations for indices 40 and 60. Standard Python plus quartic/local.py."""
import sys
from itertools import product
from pathlib import Path

assert __debug__
sys.path.insert(0,str(Path(__file__).resolve().parents[2] / "quartic"))
import local as L
from local import A


def classes(n, expected):
    L.setup(n, 0)
    b, c = L.b, L.c
    units = [L.one,-L.one,c,-c,c-1,1-c,c*(c-1),c*(1-c)]
    units += [z*(b-1) for z in units]
    sq = {v*v%8 for v in L.residues(4)}
    for (hh,r), target in zip([(1,0),(1,4),(4,1),(1,1)], expected, strict=True):
        possible = [i for i,z in enumerate(units) if z*(hh*c-r)%8 in sq]
        print(n, (hh,r), "unit indices", possible)
        assert possible == target


def disk(n, row, p, M, points, residues):
    """Check both the local logarithm and its first derivative."""
    L.setup(n,0)
    roots = a,b,c,d = L.a,L.b,L.c,L.d
    def multiplier(z):
        return [z-1, -L.one, z*(1-z)][row]
    twists = [multiplier(z) for z in roots]
    T = L.T = multiplier(c)
    assert twists[0]*twists[1]*twists[2]*twists[3] == L.one
    L.P = T*(b+d-2*a)
    L.Q = T*T*(a-b)*(a-d)
    L.M = M
    L.p = p
    L.m = m = p*p
    assert M%p != 0
    L.inv(T)
    L.inv(L.Q*(L.P**2-4*L.Q))
    assert len(points) == (2 if row == 0 else 1)
    for X,Y in points:
        assert Y*Y == X*(X*X+L.P*X+L.Q)
    logs = [L.logP(X,Y) for X,Y in points]
    span = {sum(i*v for i,v in zip(t,logs))%p for t in product(range(p),repeat=len(points))}
    assert len(span) == p**len(points)
    assert all(any(((T*z*z)%p)[1:]) for z in span if z != L.zero)
    sq = {}
    for z in L.residues(p):
        sq.setdefault(z*z%p, []).append(z)
    survived = set()
    disks = 0
    for u in range(p):
        values = [t*(u+e)%p for t,e in zip(twists,roots)]
        assert L.zero not in values
        if not all(v in sq for v in values):
            continue
        X = T*(u+a)%m
        rhs = X*(X*X+L.P*X+L.Q)
        assert rhs%p in sq
        for y0 in sq[rhs%p]:
            disks += 1
            Y = (y0+(rhs-y0*y0)*L.inv(2*y0))%m
            base = L.logP(X,Y)
            direction = (M*T*L.inv(2*Y))%p
            for j in range(p):
                if (base+j*direction)%p in span:
                    survived.add((u+p*j,y0))
                    assert direction not in span
            X1 = (X+p*T)%m
            rhs1 = X1*(X1*X1+L.P*X1+L.Q)
            Y1 = (Y+(rhs1-Y*Y)*L.inv(2*Y))%m
            assert L.logP(X1,Y1) == (base+direction)%p
    print(n,row,p,M,"logs",logs,"disks",disks,"surviving coordinates",sorted(residues))
    assert {x for x,y in survived} == residues
    survived = {(x,y) for x,y in survived if x in {-i*i%m for i in range(m)}}
    if row == 0:
        assert (T*(a-1),-T) in points
        assert survived == {((-1)%m, sign*T%p) for sign in (1,-1)}
    else:
        assert not survived


classes(20, [[2],[3],[0],[4]])
classes(30, [[1,2],[],[1,2],[4,7]])
for args in [(20,0,7,2420),(20,1,7,2420),(30,1,19,2688)]:
    L.check_row(*args)
disk(20,0,13,28772, [
    (A(-47,191,-140,12), A(-1,0,2,-1)),
    (A(-47,192,-141,12), A(1,-1))], {67,168})
disk(30,0,17,83588, [
    (A(2,-8,7,-1), A(1,-1)),
    (A(58,-179,116,-15), A(222,-676,434,-56))], {250,288})
disk(30,1,13,28788, [
    (A(65,-199,125,-16), A(255,-772,496,-64))], {161})
disk(30,2,7,2448, [
    (A(0,1,-4,1), A(1,-6,8,-3))], set())
print("All seven tests passed.")
