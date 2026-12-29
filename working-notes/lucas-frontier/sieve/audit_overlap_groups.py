"""Finite checks for overlap-groups.md and translated-polynomial.md. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def check_examples():
    ps = [1229, 1997, 2477, 1000589]
    ls = [(p - 1) // 4 for p in ps]
    assert all(prime(x) for x in ps + ls)
    j = prod((x - 1) // 2 for x in ls)
    assert all(x % 8 == 3 and pow(2, j, x) == x - 1 for x in ls)
    for count in [2, 3]:
        cs = [Fraction(3 * p, p - 1) for p in ps[:count]]
        D = prod(1 + 2*c + c*c/p for p, c in zip(ps, cs))
        assert D < {2: 50, 3: 345}[count] and 128*D < ps[-1] < prod(ps[:count])
        print("M, q, D", prod(ps[:count]), ps[-1], float(D))
    rows = []
    for H in ps:
        a, b, v = [p for p in ps if p != H]
        B = a*b
        for delta in (1, 2):
            assert test(H, B, v, delta)
        rows.append((H, v, B, (B+H-1)//v, H-1))
    assert rows == [(1229, 1000589, 4946569, 4, 1228),
                    (1997, 1000589, 3044233, 3, 1996),
                    (2477, 1000589, 2454313, 2, 2476),
                    (1000589, 2477, 2454313, 1394, 1000588)]
    print("Polynomial tests", rows)


def check_shifts(ps, bs, q):
    M = prod(ps)
    ds = [(p-1)//b for p, b in zip(ps, bs)]
    assert all(d % 2 and b*d == p-1 for p, b, d in zip(ps, bs, ds))
    groups = [[x for x in range(1, p) if pow(x, b, p)==1]
              for p, b in zip(ps, bs)]
    U = [i for i in range(M) if gcd(i, M)==1]
    multipliers = [i for i in U if all(i%p in g for p, g in zip(ps, groups))]
    # Direct enumeration of all choices of an initial point and a partner.
    counts = Counter((d-d*h)%M for d in U for h in multipliers)
    def denominator(t):
        return M//gcd(t, M)
    weights = {}
    for t in range(M):
        R = denominator(t)
        w = prod((Fraction(b-1, p-1) for p, b in zip(ps, bs) if R%p == 0),
                 start=Fraction(1))
        assert counts[t] == w*len(U)
        weights[R] = w
    cs = [Fraction((b-1)*p, p-1) for p, b in zip(ps, bs)]
    C = prod(1+c for c in cs)
    D = prod(1+2*c+c*c/p for p, c in zip(ps, cs))
    assert C == sum(r*w for r, w in weights.items())
    assert D == sum(w*v*lcm(r,t) for r,w in weights.items() for t,v in weights.items())
    assert D <= prod(3*b for b in bs)
    # Check every circular window, allowing one boundary point.
    for start in range(M):
        shifts = [(start+i)%M for i in range(1+(2*M)//q)]
        pairs = Counter((denominator(t), denominator(u))
                        for t in shifts for u in shifts if t != u)
        for (r,t), k in pairs.items():
            assert k*q*q <= 4*lcm(r,t)*(q+2*gcd(r,t))
    print("Checked shifts", ps, bs, q, M)


def test(H, B, v, delta):
    excluded = {0, delta*B%v, delta*H%v, delta*(B+H)%v}
    for j in range(min(H,B)):
        i = 1+delta*j
        if gcd(i,B) == 1 and i%v not in excluded:
            return i
    return None


def check_polynomials():
    count = 0
    for a, b, v, H in combinations([3,5,7,11,13,17,19,23,29,31], 4):
        B = a*b
        for delta in (1, 2):
            i = test(H,B,v,delta)
            assert i is not None and B+H-1 < v*(H-1)
            r = i % v
            pos = [j for j in range(1,delta*B+1,delta) if gcd(j,B)==1]
            A = [j for j in pos if j%v == r]
            C = [j+delta*H for j in pos if (j+delta*H)%v == r]
            if (a,b,v,H,delta)==(3,5,7,11,2):
                assert (A,C)==([11],[39])
            diff = set(A)^set(C)
            assert i in diff
            assert (max(diff)-min(diff))//(delta*v) < H-1
            assert any(sum(gcd(z+j,H)==1 for j in A+C) % 2 for z in range(H))
            count += 1
    print("Checked translated comparisons", count)


if __name__ == "__main__":
    check_examples()
    for params in [([3,5,7], [2,4,2], 11), ([5,13], [4,4], 17),
                   ([7,13,19], [2,4,2], 29), ([13,37], [4,4], 43),
                   ([3,5,13], [2,4,4], 31)]:
        check_shifts(*params)
    check_polynomials()
