"""Finite illustrations of the counting lemmas, not a test of the asymptotic threshold."""
from collections import Counter
from math import gcd

assert __debug__


def magnitude(i, m):
    return min(i % m, -i % m)


def overlap_test(B, M):
    """Verify the chosen residue blocks every competing multiplier in one class."""
    m = B*M
    units = [i for i in range(m) if gcd(i, m) == 1]
    family = [i for i in units if i % M == 1]
    cases = 0
    for v in (B, -B, 2*B, -2*B):
        D = abs(v)
        assert 2*D < M
        for W in range(D+1, m//2+1):
            a = -(W//2)
            I = {(a+i) % m for i in range(W)}
            J = {(a-max(0,v)+i) % m for i in range(D)}
            J2 = {(j+W) % m for j in J}
            changes = {j for j in range(m) if (j in I) != ((j+v) % m in I)}
            assert changes == J | J2 and J.isdisjoint(J2)
            candidates = [b for b in range(B) if magnitude(b*M+W, m) < D]
            assert len(candidates) <= 1
            c = 1
            if candidates and candidates[0]:
                b = candidates[0]
                p = next(j for j in range(2, B+1) if B % j == 0 and b % j != 0)
                c = next(x for x in units if (x-b*M) % p == 0)
            hits = [x for x in J if (x-c) % B == 0]
            assert len(hits) == D//B
            for x in hits:
                if gcd(x*(x+v),m) > 1:
                    continue
                assert all((u*x) % m not in changes for u in family if u != 1)
                cases += 1
    print("B, M, isolated changes", B, M, cases)
    assert cases > 0


def boxes(H,L):
    """Check all translates of equal-width intervals at separated ratios."""
    tested = 0
    for r in range(1,H):
        if gcd(r,H)>1 or any(magnitude(r*j,H)<=L for j in range(1,L+1)):
            continue
        # Absorb the start of the first interval into the second translation.
        for W in range(L,H//L+1):
            counts = Counter((r*x-y)%H for x in range(W) for y in range(W))
            assert max(counts.values())*L <= 6*W
            tested += H
    print("H, L, boxes",H,L,tested)
    assert tested > 0


def choose_b(B, M, q, L):
    """Test a relaxed numerical scale for the large-coordinate separation step."""
    m = B*M
    A = {x for x in range(m) if (x*x-1) % m == 0}
    bad = {a*u*pow(v,-1,q)%q for a in A for u in range(-L,L+1)
           for v in range(1,L+1) if u}
    b = next(j for j in range(1,m,m//q) if j%q and j%q not in bad)
    classes = {magnitude(x,M) for x in A | {a*b%m for a in A}}
    for x in classes:
        for y in classes:
            if x != y:
                ratio = x*pow(y,-1,M)%M
                assert all(magnitude(ratio*j,M)>L for j in range(1,L+1))
    print("m, L, b, number of classes",m,L,b,len(classes))


# Figure: x and 88x agree modulo 29. Changing x by 5 displaces both by 5.
assert 88*5 % 145 == 5 and 88*(-18) % 145 == 11
assert (-19+29) % 5 == 0 and gcd(-19*(-14),145) == 1
for B,M in [(3,29),(5,29),(15,67),(21,89)]:
    overlap_test(B,M)
for H,L in [(101,8),(221,10),(303,10)]:
    boxes(H,L)
choose_b(3,11*101,101,5)


def certificate(c, a):
    n = c * 3**a + 1
    # The order of 2 at every prime divisor is divisible by 3^a.
    assert c % 3 and 3**(2*a) > n
    assert pow(2, n-1, n) == 1 and gcd(pow(2, (n-1)//3, n)-1, n) == 1
    return n


p1, p2, q = certificate(14, 145), certificate(2, 320), certificate(14, 390)
assert p1 < p2 < q < p1 * p2
assert pow(2, 3**389, 3**390) == 3**390 - 1
d = 14*2*14
L = 1000*(d+3)*4
assert p1 > L and q > max(L**14, 4*d*L**2+1)
assert q < 10**188 and q > (256 * 27 * (3+2*440)**16)**2
print("Support with digit lengths", [len(str(p)) for p in (p1,p2,q)], "d, L", d, L)
