"""Enumerate the non-right candidates from the Laczkovich–Harries reduction."""
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def candidates(n):
    for m in range(1, isqrt(n)+1):
        if n % (m*m):
            continue
        q = n//(m*m)
        for a in range(1, isqrt(q)+1):
            if q % a:
                continue
            b = q//a
            if gcd(a, b) != 1 or a == b:
                continue
            for sign in (-1, 1):
                square = a*a+b*b+sign*a*b
                c = isqrt(square)
                if c*c == square:
                    yield a, b, c, m*a*b


if __name__ == "__main__":
    rows = [(n, *row) for n in range(1, 135) for row in candidates(n)]
    assert rows == [
        (15,3,5,7,15), (24,3,8,7,24), (40,5,8,7,40),
        (56,7,8,13,56), (60,3,5,7,30), (80,5,16,19,80),
        (96,3,8,7,48), (105,5,21,19,105), (105,7,15,13,105),
        (120,8,15,13,120)]
    assert list(candidates(135)) == [(3,5,7,45)]
    assert not any(list(candidates(n)) for n in range(136,160))
    assert list(candidates(160)) == [(5,8,7,80)]
    assert [n for n in range(135,160) if any(k*isqrt(n//k)**2 == n for k in (2,6))] == [150]
    for n, *row in rows:
        print(*row)
