"""Exact forward and inverse tests for the chord construction."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")


def parameter(n, i, j):
    return F(n*n - 4*i*j, 2*n*(i+j) - 8*i*j)


def inverse(a, n):
    r, den = a.as_integer_ratio()
    assert den % 2 == 0
    u, v = n*(r-den), 2*r-den
    for d in range(1, u+1):
        if u*u % d:
            continue
        p, rem1 = divmod(d+u, v)
        q, rem2 = divmod(u*u//d+u, v)
        if rem1 == rem2 == 0 and 0 < p <= q < n and p % 2 and q % 2:
            yield (n-q)//2, (n-p)//2


def point(a, b, t):
    return tuple(x + t*(y-x) for x, y in zip(a, b))


def det(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def witness(n, i, j):
    a = parameter(n, i, j)
    A, B, C, D = (0, 1), (1, 1), (1, 0), (a, a)
    P = point(C, D, F(2*i, n))
    Q = point(A, D, F(2*j, n))
    assert det(P, B, Q) == 0 and Q[0] < 1 < P[0] and P[1] < 1 < Q[1]
    for apex, start, end, k in [(B, C, P, i), (B, Q, A, j), (P, D, Q, n-i-j)]:
        for t in range(k):
            u, v = (point(start, end, F(l, k)) for l in (t, t+1))
            assert det(apex, u, v) == 2*(a-1)/n
            yield apex, u, v


if __name__ == "__main__":
    total = 0
    for n in range(3, 102, 2):
        groups = {}
        for j in range(1, n//2 + 1):
            for i in range(1, j+1):
                a = parameter(n, i, j)
                assert a > 1 and a.denominator % 2 == 0
                groups.setdefault(a, set()).add((i, j))
                total += 1
        if n <= 25:
            for a, pairs in groups.items():
                assert set(inverse(a, n)) == pairs
        assert max(a.numerator for a in groups) == (5 if n == 3 else n*n-8)
        assert len(list(witness(n, 1, min(n//2, 2)))) == n
    print(f"Darts: {total} unordered pairs, odd counts 3 through 101")
