"""Independent small checks of adaptive-layer.md. Run with Python 3 and assertions."""
from math import gcd, isqrt


def factors(n):
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def mag(x, n):
    return min(x % n, -x % n)


def W(n, x):
    return mag(x, n) % 2


def units(n):
    return [i for i in range(1, n//2+1) if gcd(i, n) == 1]


def ranks(n, ps):
    # One difference generates the entire moving space under translation.
    u = units(n)
    basis = {}

    def reduce(x):
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        return x

    for a in u:
        row = reduce(sum(W(n, a*x) << j for j, x in enumerate(u)))
        if row:
            basis[row.bit_length()] = row
    return [p for p in ps if not reduce(1 ^ (1 << u.index(mag(1+n//p, n))))]


def separate(n, q):
    m = n
    while m % q == 0:
        m //= q
    seen = {0}
    s = 0
    u = units(n)
    for x in u:
        s ^= sum((W(n, a*x) ^ W(n, (a+m)*x)) << a for a in range(1, n-m))
        if x == u[-1]:
            assert s == 0
        else:
            assert s not in seen, (n, x)
        seen.add(s)


def shifts(M, q, e, j):
    R, N = q**j, M*q**e
    d, S = R//q, N//R
    div = [1]
    for p in factors(M):
        div += [v*p for v in div]
    h = max(div)
    A = [0]*R
    for x in range(1, h*R//2+1):
        if gcd(x, h) == 1:
            A[x % R] ^= 1

    def correction(a):
        return sum(W(N//z, pow(a, -1, N//z)) for v in div for z in (v, v*q)) % 2

    u = units(N)
    checks = 0
    for t in range(1, q):
        K = t*N//(2*q)
        different = False
        for c in units(R):
            for b in (c, R-c):
                a = 1+b*S
                D = correction(1) ^ correction(a)
                F = sum(W(N, x) ^ W(N, a*x) for x in u if x <= K) % 2
                assert D == sum(W(R, b*v) ^ W(R, b*q*v) for v in div) % 2
                inv = pow(-2*b, -1, R)
                assert F == (0 if t % 2 else sum(A[i*inv % R]
                             for i in range(1, t*d, 2) if i % q) % 2)
                different |= F != D
                checks += 1
        assert different
    return checks


def reflect(q, j):
    R, d = q**j, q**(j-1)
    u = units(R)
    for s in range(1, q, 2):
        def corr(a):
            return sum(2*mag(a*x, R) < s*d for x in u if 2*x < s*d) % 2
        assert corr(2) == corr(2-2*d)


if __name__ == "__main__":
    assert ranks(125, [5]) == [5]
    mixed = other = 0
    for N in range(3, 801, 2):
        ps = list(factors(N))
        repeated = [p for p in ps if N % (p*p) == 0]
        if len(ps) < 2 or not repeated:
            continue
        good = ranks(N, repeated)
        if good:
            separate(N, ps[-1])
            mixed += 1
            other += ps[-1] not in good
    print("separated, including only smaller prime available", mixed, other)
    print("direct shifts", shifts(3, 5, 6, 3) + shifts(9, 5, 6, 3))
    for q in range(5, 44, 2):
        if list(factors(q)) == [q]:
            reflect(q, 3)
    reflect(5, 5)
    reflect(7, 5)
    print("reflection passed")
