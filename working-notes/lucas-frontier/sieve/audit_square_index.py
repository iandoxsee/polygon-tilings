"""Exact diagnostic for the two Padé pairs in square-index.md. Python 3."""
from fractions import Fraction
from math import comb, factorial


def pair(a, b):
    den = 2**b * factorial(a+b) * 4**a
    B = [den]
    for j in range(b):
        num = -(b-j)*(2*a+1-2*j)*B[-1]
        div = (j+1)*2*(a+b-j)
        assert num % div == 0
        B.append(num // div)
    c = [Fraction(comb(2*j, j), 4**j) for j in range(a+b+2)]
    product = [sum(B[j]*c[k-j] for j in range(min(k,b)+1)) for k in range(len(c))]
    assert all(z.denominator == 1 for z in product[:a+1])
    assert not any(product[a+1:-1]) and product[-1]
    return list(map(int, product[:a+1])), B


def mul(A, B):
    c = [0]*(len(A)+len(B)-1)
    for j, u in enumerate(A):
        for k, v in enumerate(B):
            c[j+k] += u*v
    return c


def check(a, b):
    A, B = pair(a, b)
    U, V = pair(a-1, b-1)
    det = [x-y for x,y in zip(mul(A,V), mul(U,B))]
    assert len(det) == a+b and not any(det[:-1]) and det[-1]


if __name__ == '__main__':
    count = 0
    for a in range(1,18):
        for b in range(1,a+1):
            check(a, b)
            count += 1
    for p in range(5,102,2):
        h = (p-1)//2
        b = (p-1)//4
        assert h+2*b+1 <= p
        check(h+b, b)
        count += 1
    print(f'{count} adjacent Padé pairs checked over the rationals')
