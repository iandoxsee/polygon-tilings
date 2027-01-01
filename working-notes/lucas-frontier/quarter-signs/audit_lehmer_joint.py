"""Finite tests of the normalized Jacobi argument for odd Lehmer indices."""
from math import gcd

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def jacobi(a, n):
    assert n > 0 and n % 2
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign *= -1
        if a % 4 == n % 4 == 3:
            sign *= -1
        a, n = n % a, a
    return sign if n == 1 else 0


def odd_terms(A, t, limit):
    # W_{2k+1} from the original recurrence, with no sampled coefficients.
    x, y = 1, A - t
    W = {}
    for i in range(1, limit + 1, 2):
        W[i] = x
        x, y = y, (A - 2*t)*y - t*t*x
    return W


def prime_factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def final_factor(n, W):
    terms = {n: 1}
    for p in prime_factors(n):
        terms.update({k//p: -m for k, m in terms.items()})
    x = y = 1
    for k, m in terms.items():
        if m == 1:
            x *= W[k]
        else:
            y *= W[k]
    assert x % y == 0
    return x//y


def normalized(W, r, s, t, modulus):
    assert W[r*s] % W[s] == 0
    return (W[r*s]//W[s]) * pow(t, -s*((r-1)//2), modulus) % modulus


def run():
    families = exchanges = mixed = returns = h_one = 0
    for t in range(-16, 17, 4):
        if not t:
            continue
        for A in range(max(1, 4*t + 1), 91, 2):
            if gcd(A, t) != 1:
                continue
            families += 1
            W = odd_terms(A, t, 127*13)
            kappa = (A % 4 == 3)
            for d in range(3, 42, 2):
                assert W[d] % 4 == pow(A, (d-1)//2, 4)
                assert jacobi(t, W[d]) == jacobi(A, W[d])
                for r in range(1, 42, 2):
                    if gcd(r, d) != 1:
                        continue
                    f = normalized(W, r, 1, t, W[d])
                    assert jacobi(f, W[d]) == jacobi(r, d)**kappa
                    exchanges += 1
            for n in range(5, 128, 2):
                C = final_factor(n, W)
                q = max(prime_factors(n))
                h = n
                while h % q == 0:
                    h //= q
                if h == 1:
                    h_one += (C % q == 0)
                    continue
                m = n//q
                for r in range(3, 14, 2):
                    if r % q == 0:
                        continue
                    f = normalized(W, r, m, t, C)
                    assert jacobi(f, C) == 1
                    mixed += 1
                    if C % q == 0:
                        assert f % q == r % q
                        assert C % (q*q) != 0
                        returns += 1
    print("Lehmer pairs, Jacobi identities, mixed symbols, mixed return symbols,"
          " prime-power old factors")
    print(families, exchanges, mixed, returns, h_one)


if __name__ == "__main__":
    run()
