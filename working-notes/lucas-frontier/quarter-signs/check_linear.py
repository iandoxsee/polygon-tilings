"""Cross-check the linear cutoff via original Ramanujan parities. Python 3.10+."""
from math import gcd, isqrt, lcm
from functools import cache

if not __debug__:
    raise RuntimeError("assertions required")


@cache
def factor(n):
    a = []
    for p in range(3, isqrt(n)+1, 2):
        if n % p == 0:
            a.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        a.append(n)
    return tuple(a)


def trace(m, e):
    # Omit the common additive bit in G. Count gcd(t,m)=m/rad(m).
    scale, ds = m, [1]
    for p in factor(m):
        scale //= p
        ds += [d*p for d in ds]
    inv = pow(e, -1, m)

    def g(j):
        i = (inv*j-1) % m
        return sum(i//(scale*d) for d in ds) % 2

    return g


def same(bits):
    first = next(bits)
    return all(x == first for x in bits)


def power_check():
    total, survivors = 0, 0
    for d in range(31, 4096, 2):
        if any(d % (p*p) == 0 for p in factor(d)):
            continue
        m = lcm(3, d)
        weight = 1 + sum(max((p-1) & (1-p), (p+1) & (-1-p))//4
                         for p in factor(m))
        for a in range(4, 14):
            e = 1 << a
            g = trace(m, e)
            inv = pow(3, -1, e)
            passed = same(g(k) ^ g((k*inv) % e) for k in range(1, e, 2))
            assert passed == (4*weight >= e), (d, e)
            assert not passed or e <= d+1
            total += 1
            survivors += passed
    print("Pure dyadic tests, surviving", total, survivors)


def odd_check():
    total, repeated, survivors = 0, 0, 0
    for n in range(3, 202, 2):
        units = [j for j in range(1, n) if gcd(j, n) == 1]
        nonsq = any(n % (p*p) == 0 for p in factor(n))
        for p in range(3, 128, 2):
            if n % p == 0 or factor(p) != (p,):
                continue
            for a in range(9):
                b = n << a
                if b <= 30:
                    continue
                for typ in range(3):
                    c = 2 if typ == 2 else 1
                    e = max(4, 1 << a) // c
                    if (1 << a) >= 4*c:
                        rows = range(1, e, 2)
                    else:
                        l = (0, 2, 1)[a]
                        rows = [((2, 0, 1)[typ] - l) % e]
                    g = trace(n*p, e)
                    passed = same(g(k+p*j) for k in rows for j in units)
                    mod = max(2, (1 << a)//c)*n
                    assert passed == (p % mod in (1, mod-1)), (n, p, a, typ)
                    assert not passed or b <= c*(p+1)
                    total += 1
                    repeated += nonsq
                    survivors += passed
    print("Odd-part tests, nonsquarefree N, surviving", total, repeated, survivors)


def three_check():
    total, passed = 0, 0
    for n in (9, 27, 81, 243, 729, 25, 125, 625):
        q = factor(n)[0]
        units = [j for j in range(1, n) if j % q]
        for d in range(5, 512, 2):
            primes = factor(d)
            if q in primes or len(primes) < 2 or any(d % (p*p) == 0 for p in primes):
                continue
            for e in (1, 2, 4, 8, 16, 32):
                g = trace(n*d, e)
                total += 1
                if not same(g(k+d*j) for k in range(0 if e == 1 else 1, e, 2) for j in units):
                    continue
                passed += 1
                m = max(2, e)*n
                assert any(d % t == 0 and t % m in (1,m-1) for t in range(3, d+1, 2))
    print("Composite tests for powers of three or five, surviving", total, passed)


if __name__ == "__main__":
    power_check()
    odd_check()
    three_check()

