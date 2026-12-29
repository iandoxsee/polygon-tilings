"""Exact binary signatures and an obstruction certificate. Python 3.10+, SymPy.
The full search can take several minutes. With --certificate only the
large obstruction is checked. No Lucas terms or numerical angles are used.
"""
from collections import Counter
from math import gcd, lcm, prod
from sys import argv
from sympy import isprime, primerange, n_order
from audit_moving import insert


def test(n):
    units = [x for x in range(1, n//2+1) if gcd(x, n) == 1]
    rows = {}
    for x in units:
        r = x if x % 2 else x+n
        word = sum((r*y//n % 2) << i for i, y in enumerate(units))
        insert(word, rows, True)
    insert((1 << len(units))-1, rows, True)  # E_{2n-1}
    # Compute the image of each coordinate vector in the quotient.
    ss = []
    for i in range(len(units)):
        v = 1 << i
        if i+1 in rows:
            b = rows[i+1] ^ v
            v = 0
            while b:
                h = b & -b
                v ^= ss[h.bit_length()-1]
                b -= h
        ss.append(v)

    def verify(indices):
        assert len(indices) == len(set(indices))
        assert insert(sum(1 << i for i in indices), rows)
        return len(indices)

    if 0 in ss:
        return verify([ss.index(0)])
    seen = {}
    for i, v in enumerate(ss):
        if v in seen:
            return verify([seen[v], i])
        seen[v] = i
    # Translate any support to include the first position.
    pairs = {}
    for i in range(1, len(ss)):
        v = ss[0] ^ ss[i]
        if v in seen:
            return verify([0, i, seen[v]])
        pairs[v] = i
    for i in range(1, len(ss)):
        for j in range(1, i):
            v = ss[i] ^ ss[j]
            if v in pairs:
                return verify([0, pairs[v], j, i])
    return 0


def certificate():
    S = [3, 5, 7, 11]
    A = [19, 73, 101, 151, 181, 241, 401, 1201]
    assert all(map(isprime, S+A))
    O = [lcm(*(int(n_order(x, y)) for y in A)) for x in S]
    assert O == [3600, 1800, 1200, 3600]
    assert all(o % (y-1) == 0 for x, o in zip(S, O) for y in S if x != y)
    print('conductor', prod(S+A), 'orders', O)
    for p in [2, 3, 5]:
        cols = [[pow(x, o//p, y) for y in A] for x, o in zip(S, O)]
        if p == 2:
            cols.append([y-1 for y in A])
        pivots = {}
        for j, y in enumerate(A):
            z = next((v[j] for v in cols if v[j] != 1), 1)
            row = [next(i for i in range(p) if pow(z, i, y) == c[j]) for c in cols]
            for k, v in pivots.items():
                row = [(a-row[k]*b) % p for a, b in zip(row, v)]
            if any(row):
                k = next(i for i, a in enumerate(row) if a)
                pivots[k] = [(a*pow(row[k], -1, p)) % p for a in row]
        assert len(pivots) == len(cols)
        print('prime', p, 'rank', len(pivots))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    certificate()
    if '--certificate' not in argv:
        small = {n for n in range(12, 2001) if n % 4 != 2}
        pairs = {p*q for p in primerange(3, 71)
                 for q in primerange(p+1, 5000//p+1)}
        results = {n: test(n) for n in sorted(small | pairs)}
        for name, family in [('small', small), ('pairs', pairs)]:
            print(name, len(family), sorted(Counter(results[n] for n in family).items()))
