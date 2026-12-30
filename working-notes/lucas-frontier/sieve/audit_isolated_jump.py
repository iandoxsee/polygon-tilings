"""Finite checks of the isolated-jump theorem. Python 3 and SymPy.
Ian Doxsee used Astra 6.3 extensively."""
from math import gcd
from sympy import divisors, factorint
from itertools import combinations


def verify(n, k, A):
    fac = factorint(n)
    assert gcd(n, 6) == 1 and len(fac) > 1 and max(fac.values()) == 1
    q = max(fac)
    b = max(A)
    m = n//q
    restricted = (q-1) % m == 0 or (q+1) % m == 0
    units = [i for i in range(1, n) if gcd(i, n) == 1]
    J = max(v-u for u, v in zip(units, units[1:]+[n+1]))
    assert J == 3
    xs = units[:len(units)//2]
    d = len(xs)
    ix = {v: j for j, v in enumerate(xs)}
    assert n > (8 if restricted else 2)*b*b*J and d > 2*k*(b*J+1)
    assert b > 4*(len(A)-1) and all(gcd(x, b) == 1 for x in A if x < b)
    rows = {d: (1 << d) - 1}

    def remainder(x):
        while x and x.bit_length() in rows:
            x ^= rows[x.bit_length()]
        return x

    for f in divisors(n)[1:]:
        folded = [min(x % f, -x % f) for x in xs]
        for a in range(3, f, 2):
            if gcd(a, f) == 1:
                s = remainder(sum(((a*x//f) & 1) << j for j, x in enumerate(folded)))
                if s:
                    rows[s.bit_length()] = s
    assert d-len(rows) == k
    assert not remainder(sum(1 << ix[x] for x in A))
    short = [x for x in xs if x <= b]
    pairs = [(x, y) for x, y in combinations(short, 2)
             if not remainder((1 << ix[x]) ^ (1 << ix[y]))]

    # Direct check using only the selected row. Compute the sum over each
    # prefix after all permutations. Ignore a common additive constant.
    cols = [0]*d
    for j, v in enumerate(xs):
        for a in A:
            i = ix[min(v*a % n, -v*a % n)]
            cols[i] ^= 1 << j
    mask = (1 << d) - 1
    # Quotient by words constant on fibers in the restricted case.
    fibers = {}
    for i, x in enumerate(xs):
        t = min(x % m, -x % m) if restricted else 0
        fibers[t] = fibers.get(t, 0) | (1 << i)
    current = 0
    seen = set()
    for col in cols:
        val = current
        for fiber in fibers.values():
            if current & (fiber & -fiber):
                val ^= fiber
        seen.add(val)
        current ^= col
    assert current in (0, mask)
    if not restricted: assert pairs == ([(14, 15)] if n == 2117 else [])
    assert len(seen) == d
    print(n, 'rank', len(rows), 'small pairs', pairs, 'distinct short-row labels', len(seen), 'of', d)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    verify(895, 2, [1, 6])
    verify(1537, 9, [1, 4, 9, 13])
    verify(2059, 5, [1, 8, 10, 13])
    verify(2117, 7, [4, 7, 13, 15])
