"""Direct integer checks for paley-rank.md. Python 3.10+, no dependencies."""
from math import gcd, isqrt, prod


def odd(n):
    return n // (n & -n)


def jac(a, n):
    assert n > 0 and n % 2
    s = 1
    a %= n
    while a:
        while not a % 2:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0


def terms(c, n, modulus=None):
    u = [0, 1]
    for j in range(2, n+1):
        x = 2*c*u[-1] + u[-2]
        u.append(x if modulus is None else x % modulus)
    return u


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def primes(n):
    a = bytearray(b'\x01')*(n+1)
    for p in range(2, n+1):
        if a[p]:
            for i in range(p*p, n+1, p):
                a[i] = 0
            yield p


def identities():
    local = full = 0
    for c in (1, 3, 5, 9, 17, 29):
        for sign in (-1, 1):
            v = [0, 1]
            for _ in range(41*23):
                v.append(2*c*v[-1] - sign*v[-2])
            for q in (17, 41):
                for a in range(1, 24):
                    for b in range(1, 29):
                        if gcd(q*a, b) != 1:
                            continue
                        lhs = jac(v[q*a]//v[a], odd(v[b]))
                        assert lhs == (1 if sign == -1 else jac(q, odd(b)))
                        local += 1
        u = terms(c, 760)
        factors = {1: 1}
        for m in range(2, len(u)):
            t = prod(factors[d] for d in divisors(m)[:-1])
            assert not u[m] % t
            factors[m] = u[m]//t
            for q in (17, 41, 73, 89, 97, 113):
                if m % q:
                    continue
                r = m
                while r % q == 0:
                    r //= q
                if r <= 2:
                    continue
                assert factors[m] % 8 == 1
                for k in range(1, 2*r+1):
                    if k % r and k % q:
                        assert jac(factors[m], odd(u[k])) == 1, (c, m, q, k)
                        full += 1
    print("Local quotients", local, "full factors", full)


def first_filter():
    # Candidates passing the necessary symbol condition need not be squares.
    for r, q, ell in [(35, 1800193921, 67), (41, 1746860020068409, 31)]:
        assert all(q % d for d in range(2, isqrt(q)+1))
        assert all(ell % d for d in range(2, isqrt(ell)+1))
        u = terms(1, r, q)
        assert q % 8 == 1 and u[r] == 0
        assert all(jac(x, q) == 1 for x in u[1:r])
        period = 2*(ell*ell-1)
        v = terms(1, period+1, ell)
        assert v[period:] == [0, 1]
        assert gcd(q, period) == 1
        j = 1
        while True:
            a = q
            for d in divisors(r):  # r is squarefree, all signs agree mod 2
                a = a*v[d*j % period]*v[d*j*q % period] % ell
            assert jac(a, ell) == -1
            j = j*q % period
            if j == 1:
                break
        print("Passes rank test, excluded at", ell, "for r =", r, "q =", q)


def groups():
    total = neg = 0
    for q in primes(20000):
        if q % 8 != 1:
            continue
        for n in range(4, 100, 2):
            if (q-1) % (2*n):
                continue
            for j in range(2, q):
                g = pow(j, (q-1)//n, q)
                if all(pow(g, d, q) != 1 for d in divisors(n)[:-1]):
                    break
            signs = [jac(pow(g, i, q)-1, q) for i in range(1, n)]
            for step in (1, -1):
                if all(a == signs[0]*step**i for i, a in enumerate(signs)):
                    assert q >= 2*n*n-5*n+3
                    total += 1
                    neg += step == -1
    print("Signed groups", total, "nonconstant weights", neg)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    identities()
    groups()
    first_filter()
