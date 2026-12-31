"""Exact finite checks for mixed-digit.md. Python 3.9+, no dependencies."""
from itertools import product
from math import gcd, prod


def squarefree_composites(limit):
    for k in range(15, limit + 1, 2):
        res, primes = k, []
        for p in range(3, k + 1, 2):
            if res % p == 0:
                res //= p
                if res % p == 0:
                    break
                primes.append(p)
        if res == 1 and len(primes) >= 2:
            yield k, primes


def upper(k):
    return [i for i in range(k // 4 + 1, k // 2 + 1) if gcd(k, i) == 1]


def check(k, primes):
    q = [int(4 * min(x, k - x) > k) for x in range(k)]
    positions = upper(k)
    d = [sum(q[t * z % k] for z in positions) % 2 for t in range(k)]
    f = d[:]
    for p in primes:
        h = k // p
        for t in range(h):
            assert sum(d[t::h]) % 2 == d[p * t]
        f = [a ^ b for a, b in zip(f, f[h:] + f[:h])]
    assert any(f), k
    subsets = [tuple(p for p, b in zip(primes, mask) if b)
               for mask in product([0, 1], repeat=len(primes))]
    divisors = [prod(s) for s in subsets]
    rates = []
    for s in subsets:
        r = sum(4 * k // p for p in s)
        for v in divisors:
            for scale in [2, 1]:
                rates.append((scale * (k // v) * gcd(v, r)**2, v, prod(s), scale))
    assert [entry for entry in rates if entry[0] == 1] == [(1, k, k, 1)]
    if k > 105:
        return 0

    n = k * k
    pos = upper(n)

    def g(x):
        return sum((x * a // n) + ((2*x+n) * a // n) for a in pos) % 2

    for t in range(k):
        u = t + (t % 2) * k
        assert g(1 + u*k) ^ g(1 - u*k) == d[t], (k, t)

    def centered(x, v):
        return 2*(x % v) - v if x % v else 0

    def j(c, e):
        num = 0
        for v, s in zip(divisors, subsets):
            mu = (-1)**(len(primes)-len(s))
            num += mu * (k // v) * sum(
                centered(c*i, v)*(centered(e*i, v)-centered(2*e*i, v))
                for i in range(v))
        assert num % 8 == 0
        return (num // 8) % 2

    count = 0
    for row in product(*(range(p+1) for p in primes)):
        c = e = t = 0
        b = 1
        for x, p in zip(row, primes):
            w = k // p * pow(k // p, -1, p)
            if x == p:
                b *= p
                c += w
            else:
                c += w*x
                t += w*x
                e += w
        bit = j(c, e) ^ j(e, c)
        assert bit == d[b*t % k], (k, row)
        assert bit == j(c-e, e) ^ j(c-e, c)
        count += 1
    return count


if __name__ == "__main__":
    cases = list(squarefree_composites(1001))
    projective = sum(check(k, ps) for k, ps in cases)
    print(len(cases), "odd squarefree composite K through 1001")
    print(projective, "projective tuples through 105")
    print(sum(k for k, ps in cases if k <= 105), "digit tests at N=K^2 through K=105")
