"""Exact diagnostics for reciprocal.md. Python 3.10 or newer, no dependencies."""
from fractions import Fraction as Q
from math import comb, isqrt


def div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q


def det(rows):
    # Fraction-free elimination over the integers. Work on a fresh copy.
    a = [row[:] for row in rows]
    n, prev, sign = len(a), 1, 1
    for k in range(n-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j] = div(a[i][j]*pivot - a[i][k]*a[k][j], prev)
        prev = pivot
    return sign*a[-1][-1]


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def v2(x):
    assert x != 0
    return (x & -x).bit_length()-1


def coeff(a, j):
    return a[j] if 0 <= j < len(a) else 0


def reverse_basis(n, j):
    b = [0]*(2*n+1)
    b[j] = b[2*n-j] = 1
    return b


def pair(F, L, A, B):
    s = A+B+1
    # Recover the square root of L^2 F by the quadratic relation.
    H = mul(F, mul(L, L))
    assert len(H) == 4*(A-B)+1
    g = [Q(1)]
    for i in range(1, s+1):
        g.append((coeff(H, i) - sum(g[j]*g[i-j] for j in range(1, i)))/Q(2))

    U = [reverse_basis(A, j) for j in range(A+1)]
    V = [reverse_basis(B, j) for j in range(B+1)]
    columns = U + [mul(v, [-c for c in g]) for v in V]
    starts = [*range(A+1), *range(B+1)]
    # Multiply row i by 4^i and column j by 4^(-start_j).
    rows = []
    for i in range(s):
        row = [Q(coeff(col, i))*Q(4)**(i-j) for col, j in zip(columns, starts)]
        assert all(c.denominator == 1 for c in row)
        rows.append([int(c) for c in row])

    # Rescale cofactors to obtain exactly 4^(AB+A) times the original minors.
    vec = []
    for k, j in enumerate(starts):
        minor = det([row[:k]+row[k+1:] for row in rows])
        vec.append((-1)**k * 4**(A-j) * minor)
    u = vec[:A+1] + vec[:A][::-1]
    v = vec[A+1:] + vec[A+1:-1][::-1]
    assert u == u[::-1] and v == v[::-1] and u[0] == v[0] != 0
    # The constant minor is the rectangular minor after triangular basis changes.
    hook = sum(v2(i+j+1) for i in range(A) for j in range(B))
    assert v2(v[0]) == 2*(A*B+A) - A*B - hook

    actual = mul(v, g)
    assert all(coeff(u, i) == actual[i] for i in range(s))
    assert coeff(u, s) != actual[s]
    return u, v


def trial(F, e, B):
    h = (len(F)-1)//2
    assert len(F) == 2*h + 1 and F[1]%2 and F[0] == 1 and F == F[::-1]
    kappa = (h+e)%2
    A = B+(h+e+kappa)//2
    L = mul([1,-1] if e else [1], [1,1] if kappa else [1])
    # Reconstruct G(t) integrally, then verify both ends of the identity.
    G, rest = [], F.copy()
    for j in range(h+1):
        G.append(rest[j])
        for i in range(2*h-2*j+1):
            rest[j+i] -= G[j]*comb(2*h-2*j, i)
    assert not any(rest)
    assert mul(G, [1,-4] if e else [1])[1]%2

    u, v = pair(F, L, A, B)
    w, r = pair(F, L, A-1, B-1)
    for a, b in ((u,v), (w,r)):
        Y = mul(b,L)
        assert len(Y) + h == len(a)
        assert Y[::-1] == [(-1)**e*x for x in Y]

    cross = [x-y for x,y in zip(mul(u,r),mul(w,v))]
    assert [i for i,c in enumerate(cross) if c] == [A+B-1]


def example():
    # Both gaps are below 1/4, certified by integer powers.
    assert 33**2 < 13**4 < 33**3
    assert 33 < 3**4 < 33**2
    assert 13 > 4*3 and 33 < 2**6
    # For a=9+2 sqrt(19), the discriminant is nonsquare and 16<a<25.
    assert 18**2-20 == 16*19 and 4**2 < 19 < 5**2
    assert 16 < 9+2*4 < 9+2*5 < 25
    assert 5**3 < 2**7 and Q(1,2)-Q(7,24)==Q(5,24)
    assert 4*Q(5,24)**2 > Q(1,8)
    lucas = [0,1]
    while len(lucas) <= 8*11**2:
        lucas.append(18*lucas[-1] - 5*lucas[-2])
    # Direct squares test on a few actual cyclotomic factors.
    for p in (3,5,7,11):
        for j in range(4):
            t = p*2**max(0,j-1)
            a, b = 33**t, (-1 if j else 1)*13**t
            n = div(a**p - b**p, a-b)
            assert isqrt(n)**2 < n
            index = 2**j*p*p
            value = div(lucas[index], lucas[index//p])
            if j:
                value = div(value, div(lucas[index//2], lucas[index//(2*p)]))
            assert isqrt(value)**2 < value


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count = 0
    polys = [[1]*p for p in (3,5,7,11,13,17,19)]
    polys += [[(-1)**i*c for i,c in enumerate(F)] for F in polys]
    polys += [[1,-1,0,1,-1,1,0,-1,1], [1,3,3,3,1],
              mul([1,1,1], [1,0,2,0,1])]
    for F in polys:
        for e in (0,1):
            for B in (1,2,3,5):
                trial(F,e,B)
                count += 1
    print(count, "adjacent pairs, both relative signs and both parities")
    example()
    print("Example gaps and 32 direct nonsquare checks passed")
