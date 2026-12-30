"""Two ways to compute the trace obstruction, plus the sign bridge.
Python 3.10+, SymPy. Ian Doxsee used Astra 6.3 extensively.
"""
from collections import Counter
from math import gcd, prod
from sympy import factorint, divisors, n_order
from audit_paired import bit


def check_trace(n, ds):
    # Work in F2[X]/(X^n-1) with X a primitive root cubed.
    mask = (1 << n) - 1

    def rotate(x, i):
        i %= n
        return ((x << i) & mask) ^ (x >> (n-i))

    def multiply(x, y, reverse=False):
        z = 0
        while x:
            b = x & -x
            i = b.bit_length() - 1
            z ^= rotate(y, -i if reverse else i)
            x ^= b
        return z

    # Real trace on symmetric polynomials. The constant has zero trace.
    t = sum(1 << i for i in range(1, n//2+1) if gcd(n,i) == 1)
    assert t.bit_count() % 2 == 0

    def conjugate(m):
        return sum(1 << (m*i % n) for i in range(n//3+1, n-n//3))

    a = conjugate(1)
    a2 = multiply(a, a)
    assert a2 == conjugate(2)
    a3 = multiply(a2, a)
    c = multiply(a, t, True)
    d = multiply(a3, t, True)

    def tr(row, x):
        return (row & x).bit_count() % 2

    k, m, cur = 1, 2, a2
    prev_c, cur_c = tr(c, a), tr(c, a2)
    partial = tr(d, a)
    while m not in (1, n-1):
        nxt = conjugate(2*m)
        nxt_c = tr(c, nxt)
        partial ^= tr(d, cur)
        value = prev_c ^ nxt_c ^ partial
        if k <= 8:
            assert value == sum(bit(i, k) for i in ds) % 2
        if value:
            assert k >= 2 and (2*m % n) not in (1, n-1)
            return k
        partial ^= tr(d, conjugate(pow(m, -1, n)))
        prev_c, cur_c = cur_c, nxt_c
        cur = nxt
        k, m = k+1, 2*m % n
    return 0


def sign_test(n, ds):
    xs = [i for i in range(1,n//2+1) if gcd(i,n) == 1]
    d = len(xs)
    pivots = {d: (1 << d) - 1}

    def reduce(row):
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        return row

    for f in reversed(ds[1:]):
        lifts = [min(i % f, -i % f) for i in xs]
        for v in range(1, f, 2):
            if gcd(v,f) > 1:
                continue
            row = reduce(sum((v*x//f % 2) << j for j,x in enumerate(lifts)))
            if row:
                pivots[row.bit_length()] = row
            if not reduce(3):  # first two coordinates
                return True
    return False


def fourth(n, q, ds):
    """Single-shift fourth-power comparison with a=3 and a=5."""
    from audit_fourth_powers import folded
    possible = any((q+s) % (n//q) == 0 for s in (-1,1))
    for d in reversed(ds[1:]):
        if possible and d % q:
            continue
        xs = [i for i in range(1,d//2+1) if gcd(i,d) == 1]
        orbit = {}
        for i in xs:
            x = i
            while x not in orbit:
                orbit[x] = i
                x = 2*x % d
                x = min(x, d-x)

        def mul(i,j):
            x = i*j % d
            return orbit[min(x, d-x)]

        def parity(it):
            ans = set()
            for i in it:
                ans ^= {i}
            return ans

        shifts = {mul(i**4,1) for i in xs if not possible or
                  (i-1) % (d//q) == 0 or (i+1) % (d//q) == 0}
        if shifts == {1}:
            continue
        t = parity(orbit[x] for x in folded(d,xs))
        for p in factorint(n//d):
            t ^= {mul(x,pow(p,-1,d)) for x in t}
        for a in (3,5):
            if d % a == 0:
                continue
            r2 = parity(mul(x,x) for x in xs if (a*x//d) % 2)
            w = parity(mul(i,j) for i in r2 for j in t)
            if any(mul(x,s) not in w for x in w for s in shifts):
                return True
    return False


if __name__ == '__main__':
    counts, admitted, missed = Counter(), [], []
    tested = odd = cyclic_count = transitive = dual = 0
    for k in range(2,9):
        m = 2**k
        s = next(j for j in range(1,12*m,3) if (j+1) % (4*m) == 0)
        # All-ones binomial row for the exponent m/2-1.
        assert sum(bit(t*pow(13,i,12*m) % (12*m), k)
                   for i in range(m//2) for t in (1,s)) % 2 == 1
    fw = set()
    for n in range(35, 5001, 2):
        fac = factorint(n)
        if 3 in fac or len(fac) < 2 or max(fac.values()) != 1:
            continue
        ds = divisors(n)
        k = check_trace(n, ds)
        assert k, n
        counts[k] += 1
        if n in (35, 65, 91, 329, 655, 1729, 2263):
            print(n, k)
        if n > 1200:
            continue
        r = int(n_order(2, n))
        if pow(2,r//2,n) == n-1:
            r //= 2
        tested += 1
        q = max(fac)
        cyclic = len(fac) == 2 and any(p % 4 == 3 for p in fac)
        if fourth(n,q,ds):
            fw.add(n)
        if sign_test(n,ds):
            dual += 1
            cyclic_count += int(bool(r % 2 or cyclic))
            p = min(fac)
            local = len(fac) == 2 and pow(p, (q-1)//2, q) == q-1
            if r % 2 or cyclic or local:
                admitted.append(n)
                odd += r % 2
                transitive += 2*r == prod(p-1 for p in fac)
                continue
        missed.append(n)
    print(sum(counts.values()), sorted(counts.items()))
    print("tested, sign, odd-order bridge, with cyclic, combined, transitive",
          tested, dual, odd, cyclic_count, len(admitted), transitive)
    print("bridge", admitted, "remaining", len(missed))
    halving = {95,115,235,413,517,655,917}
    combined = fw.union(admitted)
    print("fourth, overlap, union, adding eight-support paper within domain",
          len(fw), len(fw.intersection(admitted)), len(combined), len(combined | halving))
    print("misses", sorted(set(missed)-fw-halving))
