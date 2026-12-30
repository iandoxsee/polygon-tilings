"""Checks for paired.md, using the log derivative of the real cyclotomic polynomial."""
from functools import lru_cache
from math import isqrt


def test_mask(k):
    m = 1 << k
    t = (1 << (m+2)) ^ (1 << (2*m+1))
    for i in range(k):
        t ^= (1 << (3*(1 << i)+1)) ^ (1 << (3*(1 << i)+m))
    return t


@lru_cache(None)
def series(p):
    # v(x) = 1 + sum of traces at 1+x.
    a, b, v = 0, 3, 1
    for i in range(p//2):
        v ^= b
        a, b = b, a ^ b ^ (b << 1)
    assert v & 1
    s = (v & int("aa"*(1+p//16), 16)) >> 1
    bits = 0
    for i in range(1, 641):
        if s & 1:
            bits |= 1 << i
            s ^= v
        s >>= 1
    return bits


def bit(n,k):
    return (series(n) & test_mask(k)).bit_count() % 2


def check_shift(k):
    m = 1 << k
    for p in range(1,6*m,2):
        if p%3:
            assert bit(p,k) != bit(p+6*m,k)
            assert bit(p,k) == bit(12*m-p,k)
    survivors = [p for p in range(1,12*m,2) if p%3 and
                 not any(bit(p,j) for j in range(2,k+1))]
    assert survivors == [1,5,7,11,12*m-11,12*m-7,12*m-5,12*m-1]


def check_sign(p,m):
    def val(j):
        return -min(j%p,-j%p)
    for i in range(1,p//2+1):
        a,b,c,f = (val(j*i) for j in (1,2,m,2*m))
        if (p+3*b)*(p+3*f)<0:
            twist = (p+3*a)*(p+3*b)*(p+3*c)*(p+3*f)
            assert twist*(a-b)*(f-c)>0
            assert twist*(a-c)*(f-b)>0


if __name__=='__main__':
    for k in range(2,9):
        check_shift(k)
    for p in range(13,1500):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        for k in range(2,9):
            assert 2*(1<<k)+2<p
            check_sign(p,1<<k)
            if bit(p,k):
                break
        else:
            raise AssertionError(p)
    print("Shift and survivor checks through m=256 and prime sign checks through 1499 passed.")
