"""Exact verification for cancellation.md. Python 3.10+, NumPy.
Only the explicit repair needs NumPy. Use --weights for a short certificate.
"""
from functools import cache
from math import prod, isqrt
import sys


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


q, L = 147457, 16384
assert prime(q) and (q-1) % L == 0
gen = next(x for x in range(2, q) if pow(x, L//2, q) == q-1)
log = {pow(gen, j, q): j for j in range(L)}
assert len(log) == L
candidates = sorted(((j & -j, x) for x, j in log.items()
                     if x > 3 and prime(x)), reverse=True)
selected = candidates[:625]
primes = [x for w, x in selected]
h = prod(primes)
assert sum(w for w, x in selected) == L and min(primes) == 41
assert all(pow(x, L//w, q) == 1 and pow(x, L//(2*w), q) == q-1
           for w, x in selected)
assert all(w <= L//4 for w, x in selected)


@cache
def classes(D):
    # R[u] has bit j for the parity of divisors v with residues u and gen^j.
    R = {1: 1}
    mask = (1 << L)-1
    for v in primes:
        j = log[v]
        S = R.copy()
        for u, word in R.items():
            rotated = ((word << j) & mask) | (word >> (L-j))
            S[u*v % D] = S.get(u*v % D, 0) ^ rotated
        R = S
    return [(u, x) for x, j in log.items() for u in R if R[u] >> j & 1]


def folded_check(a):
    bits = set()
    for u, v in classes(4*a):
        if a > 1 and u % (2*a) != 1:
            v = -v % q
        bits.symmetric_difference_update([v])
    assert not bits


def blocks(a):
    # At current cofactor f store counts through i*q*f/(2*a) in each
    # nonzero residue mod q, omitting multiples of primes of f.
    units = np.arange(1, q, dtype=np.int64)
    U = range(1, 4*a, 2)
    B = {i: ((i*q//(2*a)+q-units)//q % 2).astype(np.uint8) for i in U}
    for v in primes:
        I = (units*pow(v, -1, q)) % q - 1
        B = {i: B[i*v % (4*a)] ^ B[i][I] for i in U}
    # Slot 0 means no extra condition on a unit.
    return {i: np.r_[int(z.sum()) % 2, z].astype(np.uint8) for i, z in B.items()}


def signs(a, b, B, c):
    # Half-block contributions vanish by the separate a=1 check.
    I = np.arange(1, a*q, 2, dtype=np.int64)
    r = (-pow(2*c, -1, q)*I) % q
    W = np.empty_like(I)
    for i in range(1, 4*a, 2):
        W[i//2::2*a] = B[i*pow(q, b-1, 4*a) % (4*a)][r[i//2::2*a]]
    t = np.arange(1, q, dtype=np.int64)
    return np.r_[0, W.cumsum()][(t*a)//2] % 2


def digit(a, b, c):
    # Only the terms with q absent from v survive in the difference.
    H = h*pow(q, b, 4*a) % (4*a)
    bit = 0
    for u, v in classes(4*a):
        z = H*pow(u, -1, 4*a) % (4*a)
        k = -v*c*pow(a, -1, q) % q
        k += q*((-1-k*z)*pow(q*z, -1, a) % a)
        if 2*k >= a*q:
            k -= a*q
        assert (1+k*z) % a == 0
        bit ^= ((1+k*z)//a) % 2
    return bit


def sieve(a, b, B, count, T):
    base = digit(a, b, 0)
    for c in range(1, count+1):
        y = signs(a, b, B, c)
        d = digit(a, b, c) ^ base
        T &= ((y == 0)+2*(y == d)).astype(np.uint8)
    print('a, b, rows, zero left, correction left',
          a, b, count, int((T & 1).sum()), int((T >> 1).sum()), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    print('primes, decimal digits in h, weight', len(primes), len(str(h)), L)
    for a in (1, 2, 3):
        folded_check(a)
    print('All normalized subset counts vanish for a=1,2,3')
    if '--weights' in sys.argv:
        sys.exit()
    import numpy as np
    for a in (1, 2, 3):
        assert all(not z.any() for z in blocks(a).values())
    assert q % 16 == q % 24 == 1
    T = np.full(q-1, 3, dtype=np.uint8)
    A = blocks(4)
    sieve(4, 1, A, 17, T)
    assert list(np.flatnonzero(T)+1) == [36864, 110593]
    sieve(6, 1, blocks(6), 1, T)
    assert not T.any()
    assert pow(q, 4, 20) == 1
    B = blocks(5)
    for b in range(1, 5):
        T.fill(3)
        sieve(5, b, B, 20, T)
        assert not T.any()

    # Exact comparison of the 32-bit words, with one extra slot for the extremes.
    W = np.zeros(q, dtype=np.int64)
    for c in range(1, 13):
        W[1:] ^= signs(4, 1, A, c) << (c-1)
    for b in range(1, 5):
        V = W.copy()
        for c in range(1, 21):
            V[1:] ^= signs(5, b, B, c) << (c+11)
        assert len(np.unique(V)) == q
        print('b, distinct words', b, q)
