"""Exact checks of the example in free-support.md. Python 3.9+, no dependencies."""
from itertools import product
from math import comb, gcd, isqrt, prod

P, Q = 2, -114591524093
A = (5560421, 77929)
S = (3, 7)
TABLE = ((41, 6, 477056, 3, (15, 39, 7)), (17, 3, 63759, 5, (1, 11, 3, 14)))


def prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p)+1))


def bit(x, p):
    b = pow(x, (p-1)//2, p)
    assert b in (1, p-1)
    return int(b == p-1)


def trace(k, x, p):
    a, b = 2, x
    for _ in range(k):
        a, b = b, (x*b - a) % p
    return a


def check_row(i):
    p, other = A[i], A[1-i]
    h, g, x, d, expected = TABLE[i]
    assert prime(h) and prime(p) and p > 30 and p % 4 == 1 and not bit(other, p)
    assert (P*P - (x+2)*Q) % p == 0
    # x is the trace of a primitive h-th root since h is prime.
    assert x % p != 2 and trace(h, x, p) == 2
    y = trace((h+1)//2, x, p)
    assert (y*y - 2) % p == x
    T = [0, 1]
    for _ in range(2, h+1):
        T.append((y*T[-1] - T[-2]) % p)
    assert T[-1] == 0
    logs = {pow(g, j, h): j for j in range(h-1)}
    assert len(logs) == h-1
    length = (h-1)//2
    length &= -length
    assert d < length
    for k, j in logs.items():
        assert bit(T[k], p) == comb(j % length, d) % 2
    shifts = tuple(logs[r % h] for r in S+(other,)+((2,) if i else ()))
    assert shifts == expected
    assert sum(j & -j for j in shifts) == d
    # Check all starting points on the full cyclic group, without using weight.
    f = [bit(T[pow(g, j, h)], p) for j in range(h-1)]
    print('p =', p, 'period', length, 'shifts', shifts)
    print('  initial', ''.join(map(str, f[:length])))
    for s in shifts:
        f = [x ^ f[(j+s) % len(f)] for j, x in enumerate(f)]
        print('  shift', s, ''.join(map(str, f[:length])))
    assert all(f)


def lucas(k, p):
    def mul(m, n):
        a, b, c, d = m
        e, f, g, h = n
        return (a*e+b*g) % p, (a*f+b*h) % p, (c*e+d*g) % p, (c*f+d*h) % p
    u, v = (1, 0, 0, 1), (P, -Q, 1, 0)
    while k:
        if k & 1:
            u = mul(u, v)
        v = mul(v, v)
        k //= 2
    return u[2]


def check_original():
    count = 0
    for i, p in enumerate(A):
        for exps in product((1, 2, 3, 9), repeat=3):
            for a in ((1, 2, 3, 5, 11, 24) if i else (0,)):
                primes = S+(A[1-i],)+((2,) if a else ())
                l = 2**a * prod(r**e for r, e in zip(primes, exps))
                # Mobius inversion using U_k modulo p, independent of the trace table.
                value = 1
                for flags in product((0, 1), repeat=len(primes)):
                    k = l // prod(r for r, take in zip(primes, flags) if take)
                    v = lucas(k, p)
                    assert v != 0
                    value = value * pow(v, (-1)**sum(flags), p) % p
                assert bit(value, p)
                count += 1
    print('Independent cyclotomic comparisons:', count)


def check_limitation():
    q = 129121
    assert prime(q) and prime(83)
    U = [0, 1]
    for i in range(2, 170):
        U.append(2*U[-1]+U[-2])
    assert U[15] == 1345*U[3]*U[5]
    assert all((q-1) % m == 0 for m in (4*1345, 3*8, 5*24))
    assert not bit(1345, q)
    # At 5 the sampled numerator and denominator both vanish. Check mod 25.
    for p, l, drop in ((3, 5, 1), (5, 3, 5)):
        m = p*drop
        v = [2, 2]
        for j in range(2, q+1):
            v.append((2*v[-1] + v[-2]) % m)
        num = v[q]**2 + 1 if l == 3 else v[q]**4+3*v[q]**2+1
        den = U[l]
        assert gcd(den, m) == drop and (num-den) % m == 0
    assert U[168] % 83 == 0 and U[169] % 83 == 1
    assert q % 168 == 97 and q*q % 168 == 1
    def G(j):
        return U[15*j % 168]*U[j]*pow(U[3*j % 168]*U[5*j % 168], -1, 83) % 83
    assert (G(1), G(97)) == (17, 55)
    assert bit(17, 83) != bit(55, 83)
    print('All index tests pass, but the two values modulo 83 give opposite bits.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Leave assertions enabled')
    assert P*P > 4*Q and gcd(P, Q) == 1
    for i in range(2):
        check_row(i)
    check_original()
    check_limitation()
