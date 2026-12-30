"""Finite checks only. Python standard library, with assertions enabled."""
from math import gcd, isqrt
from itertools import product

assert __debug__


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))


def row(h, p, z):
    """Verify exact period h using the normalized Lucas recurrence."""
    assert prime(p) and p % 4 == 1 and (z*z - 4) % p
    U = [0, 1]
    for _ in range(2*h):
        U.append((z*U[-1] - U[-2]) % p)
    assert U[:h+1] == U[h:2*h+1] and all(U[1:h])
    eta = [0] + [int(pow(x, (p-1)//2, p) == p-1) for x in U[1:h]]
    assert all(eta[j] == eta[-j] for j in range(1,h))
    return ''.join(str(eta[j]) for j in range(2,h//2+1) if gcd(j,h)==1)


for h, probes, want in [
    (7, [(13,7), (13,8), (13,10), (29,18), (29,3), (29,7)],
     ['10','11','01']*2),
    (9, [(17,7), (37,5)], ['11','10']),
    (11, [(89,7), (109,19), (197,79), (241,28)], ['1111','1100','1010','1011'])
]:
    actual = [row(h,p,z) for p,z in probes]
    assert actual == want
    print("h =", h, "prime, trace, slope, row")
    for (p,z), v in zip(probes, actual):
        print(p, z, z*z%p, v)
    if h == 7:
        assert all(actual[i] != actual[3+j] for i,j in product(range(3),repeat=2) if i!=j)
    else:
        span = {0}
        for v in actual:
            span |= {b ^ int(v,2) for b in span}
        assert len(span) == 2**len(actual)


def mixed(r, a):
    """One bit at a time, using square representatives."""
    h = r**a
    assert prime(r) and r%4==3 and a>=2
    G = sorted({x*x % h for x in range(1,h) if x % r})
    d = len(G)
    assert 2*d == (r-1)*r**(a-1)
    shifts = [1+h//r]
    for v in range(2,(r-1)//2+1):
        if prime(v) and d%v==0:
            shifts.append(next(x for x in G if x!=1 and pow(x,v,h)==1))
    word = {x: int(x>h//2) for x in G}
    for k in shifts:
        word = {x: word[x] ^ word[k*x%h] for x in G}
    witnesses = [x for x in G if word[x]]
    assert witnesses
    print("h =",h,"shifts",shifts,"first witness",witnesses[0])
    if h == 49:
        old = [x for x in range(1,h) if pow(x,r-1,h)==1]
        assert old == [1,18,19,30,31,48]
        assert shifts == [8,18] and word[1] == 1
        assert 8*18 % h == 46


for r in (3,7,11,19,23,31,43):
    mixed(r,2)
