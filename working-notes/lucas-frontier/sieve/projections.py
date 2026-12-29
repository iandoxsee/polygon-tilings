"""Simultaneous sign projections. Python 3.10+, standard library only.

These ranks use E_r at divisors of h, not all units of the real field.
Each column is a binary word with one bit per (t,r). Counts are exact.
"""
from itertools import accumulate, combinations_with_replacement
from math import gcd, isqrt
from operator import xor


def rank(words):
    pivots = {}
    for w in words:
        while w:
            i = w.bit_length()
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
    return len(pivots)


def pack(bits):
    return sum((b & 1) << i for i,b in enumerate(bits))


def signs(j, tests):
    return pack(r*j//t + j//t for t,r in tests)


def first_prime(h, sign):
    q = 2*h + sign
    while not all(q % d for d in range(2, isqrt(q)+1)):
        q += 2*h
    return q


def direct(h, q, tests, expected):
    # Evaluate the original floors separately at every allowed position.
    prefix = [0]
    for j in range(1,h//2+1):
        prefix.append(prefix[-1] ^ (signs(j,tests) if gcd(j,h)==1 else 0))
    seen = set()
    word = 0
    for k in range(h*q//2+1):
        if gcd(k,h*q)==1:
            word ^= signs(k,tests)
        b = k % h
        assert word == prefix[min(b,h-1-b)] ^ prefix[k//q]
        seen.add(word)
    assert seen == expected
    return h*q//2+1


def sample(h):
    assert h>1 and h%2==1 and all(h%(t*t) for t in range(2,isqrt(h)+1))
    tests = [(t,r) for t in range(2,h+1) if h%t==0
             for r in range(1,2*t,2) if gcd(r,t)==1]
    places = [j for j in range(1,h//2+1) if gcd(j,h)==1]
    n = len(places)
    assert len(tests)==h-1
    rows = [pack(r*j//t + j//t for j in places) for t,r in tests]
    ones = (1<<n)-1
    assert ones in rows
    # Modulo constants choose the representative vanishing at j=1.
    d = rank(row ^ (ones if row&1 else 0) for row in rows)
    cols = [signs(j,tests) for j in places]
    assert rank(rows)==rank(cols)==d+1
    assert rank(w^cols[0] for w in cols)==d

    prefix = list(accumulate(cols,xor,initial=0))
    pairs = {a^b for a,b in combinations_with_replacement(prefix,2)}
    # Keep the constant test when counting distinct raw sums.
    i = tests.index((h,2*h-1))
    odd = sum((w>>i)&1 for w in pairs)
    even = len(pairs)-odd
    # At these mixed levels the full list sums to zero.
    assert prefix[-1]==0
    assert len(pairs)<=1+n*(n-1)//2
    print(h,n,d,len(pairs),even,odd,f'{n*((n+1)**2//4)}/2^{n-2}')
    if h<=105:
        for sign in (-1,1):
            q = first_prime(h,sign)
            yield h,q,direct(h,q,tests,pairs)


if __name__=='__main__':
    print('h degree d sums even odd all-unit-upper-bound-before-cap')
    checks = []
    for h in (15,21,33,35,55,65,77,105,165,385):
        checks.extend(sample(h))
    print('direct prefix checks (h,q,cutoffs)')
    for row in checks:
        print(*row)
    print('total cutoffs',sum(c for h,q,c in checks))
