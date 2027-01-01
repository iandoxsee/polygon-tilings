"""Cubic unramified classes and a period-six local test. Standard Python only."""
from math import isqrt


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def minus_det(p, g):
    """Exact Bareiss determinant of H acting on Z[X]/(X^d+1)."""
    d = p // 2
    a = [pow(g, j, p) for j in range(d)]
    h = [1 + a[-1] - p] + [a[j] - a[j-1] for j in range(1, d)]
    A = [[h[i-j] if i >= j else -h[i-j] for j in range(d)] for i in range(d)]
    prev = sign = 1
    for k in range(d-1):
        if not A[k][k]:
            i = next(i for i in range(k+1, d) if A[i][k])
            A[k], A[i] = A[i], A[k]
            sign *= -1
        row = A[k]
        pivot = row[k]
        assert pivot != 0
        for r in A[k+1:]:
            for j in range(k+1, d):
                r[j] = (pivot*r[j] - r[k]*row[j]) // prev
        prev = pivot
    return sign * A[-1][-1]


def check(p, g, ell, z, a, b, r):
    assert all(map(prime, [p, ell, r, (p//2)//6]))
    d = p // 2
    assert d in (6*23, 6*29)
    assert len({pow(g, i, p) for i in range(p-1)}) == p-1
    assert ell % p == 1 and pow(z, p, ell) == 1 and z != 1
    det = minus_det(p, g)
    assert det % 32 == 16
    print(f'p={p}, g={g}, det mod 32={det % 32}')

    # Vectors of length p represent polynomials mod X^p - 1.
    def const(u):
        return [u] + [0]*(p-1)

    def add(*vs):
        return list(map(sum, zip(*vs)))

    def mul(u, v):
        w = const(0)
        for i, x in enumerate(u):
            if x:
                for j, y in enumerate(v):
                    w[(i+j) % p] += x*y
        return w

    def reduced(u):
        return [v-u[-1] for v in u[:-1]]

    def rational(u):
        w = reduced(u)
        assert not any(w[1:])
        return w[0]

    periods = [const(0) for _ in range(3)]
    for j in range(p-1):
        periods[j % 3][pow(g, j, p)] = 1
    beta = [add(const(a), [b*x for x in v]) for v in periods]
    root = const(1) if p == 277 else add(const(1), periods[2])
    assert all(x % 4 == 0 for x in reduced(add(beta[0], [-j for j in mul(root, root)])))
    tr = rational(add(*beta))
    pairs = rational(add(*(mul(beta[j], beta[j-1]) for j in range(3))))
    norm = rational(mul(beta[0], mul(beta[1], beta[2])))
    assert norm == r*r and pairs % r != 0
    print(f'  trace={tr}, pair sum={pairs}, norm={r}^2, square mod 4 checked')

    def evaluate(v):
        return sum(x*pow(z, j, ell) for j, x in enumerate(v)) % ell

    values = list(map(evaluate, beta))
    chi = [pow(j, ell//2, ell) for j in range(ell)]
    chi = [u if u < 2 else -1 for u in chi]
    signs = [chi[x] for x in values]
    assert sorted(signs) == [-1, -1, 1]
    print(f'  ell={ell}, z={z}, periods={list(map(evaluate, periods))}')
    print(f'  conjugates={values}, characters={signs}')

    eta = [(pow(z, i, ell) + pow(z, -i, ell)) % ell
           for i in (pow(g, j, p) for j in range(d))]
    assert len(set(eta)) == d
    for v in (None, 1, -1):
        def passes(x):
            for i, t in enumerate(eta):
                u = eta[(i+6) % d]
                y = 1 if x is None else (x-t)*(x-u)
                if v is not None:
                    y *= (v-t)*(v-u)
                if chi[y % ell] == -1:
                    return False
            return True
        survivors = [x for x in [None, *range(ell)] if passes(x)]
        assert survivors == ([None, 2, ell-2] if v is None else [v % ell])
        print(f'  v={v}, survivors={survivors} (None means infinity)')
    # Narrow binary rank of the cubic field, using signed principal relations.
    from fractions import Fraction

    def coordinates(u):
        out = [u[pow(g, j, p)] - u[0] for j in range(3)]
        assert all(u[pow(g, j, p)] - u[0] == out[j % 3] for j in range(p-1))
        return out

    A, B, C = coordinates(mul(periods[0], periods[0]))
    D, E, F = coordinates(mul(periods[0], periods[1]))
    # T_0^2 = A*T_0+B*T_1+C*T_2 and similarly T_0*T_1.
    # Check discriminant of the period basis.
    def trace(u):
        return -sum(coordinates(u))

    def det3(m):
        return sum(m[0][j]*(m[1][j-2]*m[2][j-1]-m[1][j-1]*m[2][j-2])
                   for j in range(3))

    assert det3([[trace(mul(x, y)) for y in periods] for x in periods]) == p*p
    assert B != C

    def poly(x):
        t = a+b*x
        return t**3-tr*t*t+pairs*t-norm

    def t1(x):
        return (x*x-(A-C)*x+C)/(B-C)

    boxes = []
    for i in range(-30, 30):
        lo, hi = Fraction(i), Fraction(i+1)
        if poly(lo)*poly(hi) >= 0:
            continue
        for _ in range(16):
            mid = (lo+hi)/2
            if poly(lo)*poly(mid) < 0:
                hi = mid
            else:
                lo = mid
        assert poly(lo)*poly(hi) < 0
        boxes.append((lo, hi))
    assert len(boxes) == 3

    roots = {}
    for q in range(2, 2*p//9+1):
        if not prime(q) or pow(q, (p-1)//3, p) != 1:
            continue
        roots[q] = []
        for x in range(q):
            for y in range(q):
                w = -1-x-y
                if all((u*u-A*u-B*v-C*t) % q == 0 and (u*v-D*u-E*v-F*t) % q == 0
                       for u,v,t in [(x,y,w), (y,w,x), (w,x,y)]):
                    roots[q].append((x, y))
        assert len(roots[q]) == 3

    def relation(t, u, v):
        elem = add(const(t), [u*x for x in periods[0]], [v*x for x in periods[1]])
        conjugates = [[0]*p for _ in range(3)]
        for j in range(3):
            for i,x in enumerate(elem):
                conjugates[j][i*pow(g,j,p) % p] = x
        n = abs(rational(mul(conjugates[0], mul(*conjugates[1:]))))
        assert n
        result = 0
        for i,(lo,hi) in enumerate(boxes):
            val = t+u*lo+v*t1(lo)
            error = (hi-lo)*(abs(u)+Fraction(abs(v)*(60+abs(A-C)),abs(B-C)))
            assert abs(val) > error
            if val < 0:
                result |= 1 << i
        for j,(q, choices) in enumerate(roots.items(), 1):
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            ids = [i for i,(x,y) in enumerate(choices) if (t+u*x+v*y) % q == 0]
            assert e == len(ids) or (len(ids) == 1 and e > 0)
            if len(ids) > 1 or e % 2:
                result |= sum(1 << (3*j+i) for i in ids)
        assert n == 1
        return result

    samples = {
        277: [(0,-1,0),(0,0,-1),(-1,-1,0),(-1,0,-1),(-1,-2,0),(-1,0,-2),
              (-3,-1,0),(-3,0,-1),(-3,0,1),(-3,1,0),(-1,-2,1),(-4,0,1),
              (-5,0,1),(-5,1,0)],
        349: [(0,-1,0),(0,0,-1),(-2,-1,0),(-2,0,-1),(-2,0,1),(-2,1,0),
              (-1,-1,1),(0,-2,-1),(-3,-1,0),(-3,0,-1),(-2,1,-1),(-1,1,2),
              (-4,0,1),(-4,1,0),(-3,1,-1),(-2,1,-2),(-2,1,2),(0,-2,-3)]
    }
    pivots = {}
    for args in [(-1,0,0)] + [(q,0,0) for q in roots] + samples[p]:
        row = relation(*args)
        while row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        assert row
        pivots[row.bit_length()] = row
    cols = 3*len(roots)+3
    assert cols - len(pivots) == 2
    print(f'  split primes={list(roots)}, signed generators={cols}, rank={len(pivots)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check(277, 5, 1109, 16, 29, -4, 13)
    check(349, 2, 3491, 1024, 9, 1, 11)
