"""Check the elementary order and valuation steps without calling abc."""
from math import gcd, prod, isqrt
from collections import Counter


def primes(n):
    i = 2
    while i*i <= n:
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        yield n


def divisors(n):
    for i in range(1, isqrt(n)+1):
        if not n % i:
            yield i
            if i*i != n:
                yield n//i


def orders():
    tests = old = shared = 0
    for n in range(2, 2001):
        ds = list(divisors(n))
        for m in ds:
            k = n//m
            ps = [p for p in primes(k) if m % p]
            for d in ds:
                if d//gcd(d, k) != m:
                    continue
                tests += 1
                shared += gcd(m, k) > 1
                if d == n:
                    continue
                old += 1
                # For a root of order d, g^(k/p) must be the unique
                # pth root of g^k in the mth roots, computed by inversion.
                assert any(n//p % d == 0 and
                           (k//p - k*pow(p, -1, m)) % d == 0 for p in ps)
    print("Order tests, old orders, overlapping m and k", tests, old, shared)


def recurrence():
    counts = Counter()
    for P in range(1, 9):
        for Q in range(-7, 8):
            if not Q or gcd(P, Q) != 1:
                continue
            delta = P*P-4*Q
            u = [0, 1]
            for _ in range(41):
                u.append(P*u[-1]-Q*u[-2])
            if 0 in u[1:]:
                continue
            counts["pairs"] += 1
            counts["complex pairs"] += delta < 0
            for n in range(3, 43):
                # Small exact integer cases only, to keep trial division cheap.
                if abs(u[n]) > 10**11:
                    continue
                good = {}
                for l in primes(abs(u[n])):
                    if (2*n*Q*delta) % l == 0:
                        continue
                    d = next(j for j in range(1, n+1) if u[j] % l == 0)
                    e, v = 0, u[n]
                    while v % l == 0:
                        v //= l
                        e += 1
                    good[l] = d, e
                expected = prod(l for l, (d, e) in good.items() if d == n and e == 1)
                for m in divisors(n):
                    k = n//m
                    # Möbius inversion on sampled terms computes the product
                    # over all primitive m-th roots without factoring in fields.
                    vals = {i: abs(u[k*i]) for i in divisors(m)}
                    for i in sorted(vals):
                        for j in vals:
                            if j > i and j % i == 0:
                                vals[j], rem = divmod(vals[j], vals[i])
                                assert not rem
                    block = vals[m]
                    while (a := gcd(block, 2*n*Q*delta)) != 1:
                        block //= a
                    selected = {l: (d,e) for l,(d,e) in good.items() if d//gcd(d,k) == m}
                    assert block == prod(l**e for l, (_, e) in selected.items())
                    assert prod(l for l, (d,e) in selected.items() if d == n and e == 1) == expected
                    rad = prod(selected)
                    single = prod(l for l, (_, e) in selected.items() if e == 1)
                    assert rad*rad <= block*single
                    counts["sampled blocks"] += 1
                    counts["old contacts"] += sum(d < n for d,e in selected.values())
                    counts["multiple contacts"] += sum(e > 1 for d,e in selected.values())
                    counts["simple new contacts"] += sum(d == n and e == 1 for d,e in selected.values())
    print(dict(counts))
    assert counts["multiple contacts"] and counts["old contacts"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    orders()
    recurrence()
