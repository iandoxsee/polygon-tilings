"""Finite audit for rank-divisors.md. Python 3.10+, standard library."""
from math import gcd, prod, isqrt
from itertools import combinations


def primes(n):
    n = abs(n)
    assert n
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def divisors(K):
    return [(prod(z), (-1)**len(z)) for j in range(len(K)+1) for z in combinations(K, j)]


def U(P, Q, n, mod=None):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, P*y-Q*x
        if mod:
            x, y = x % mod, y % mod
    return x


def bits(K, q, d):
    A, B = set(), set()
    def fold(x):
        return min(x % d, -x % d)
    for e, _ in divisors(K):
        A ^= {fold(e)}
        if q % 4 == 1 and pow(e, (q-1)//4, q) != 1:
            B ^= {fold(e)}
    return not A, B, {fold(q*b) for b in B} == B


def example(P, Q, q, H, d, ell, sign):
    assert prime(q) and prime(ell) and q % d not in (0, 1, d-1)
    assert (q-sign) % H == 0 and q % 24 == sign % 24
    assert pow(P*P-4*Q, (q-1)//2, q) == sign % q
    K = tuple(primes(H))
    s = H//prod(K)
    assert max(K) > 3 and gcd(P, Q) == 1 and Q % 2
    assert U(P, Q, H, q) == 0 and all(U(P, Q, H//r, q) for r in K)
    A, B, stable = bits(K, q, d)
    assert A and H == prod(K) and U(P, Q, s*d) % ell == 0
    if sign == -1:
        small = 2*3*5*7*11*P*Q*(P*P-4*Q)*U(P,Q,6)
        assert all(pow(p, (q-1)//2, q) == 1 for p in primes(small))
        assert pow(ell, (q-1)//2, q) == q-1
    else:
        assert stable and B == {2, 7}
        assert all(pow(p, (q-1)//4, q) == 1 for p in primes(2*Q*U(P,Q,6)))
        assert pow(ell, (q-1)//4, q) == q-1
    print('Example', (P,Q), q, 'rank', H, 'd', d, 'U', U(P,Q,s*d),
          'obstruction', ell, 'B' if sign == 1 else '', sorted(B) if sign == 1 else '')


def generator(l):
    fac = tuple(primes(l-1))
    return next(x for x in range(2, l) if all(pow(x, (l-1)//p, l) != 1 for p in fac))


def choices():
    for q in (73, 97, 193, 241, 313, 337, 409, 601, 1009):
        for k, _ in divisors(tuple(primes(q-1))):
            K = tuple(primes(k))
            if k > 1 and max(K) > 3:
                yield q, K


def automatic():
    cases = 0
    for q, K in choices():
        for d in range(1, 101):
            if q == d:
                continue
            m = max(1, sum(gcd(j,d) == 1 for j in range(d))//2)
            if m & (m-1) or sum(d % r != 0 for r in K) < m:
                continue
            A, _, stable = bits(K,q,d)
            assert A and stable
            cases += 1
    print('Automatic criteria checked', cases)


def references():
    # Split test field with explicit roots. Construct the coset polynomials
    # from Phi_k, independently of the T_I orbit calculation.
    counts = [0, 0, 0, 0]
    for q, K in choices():
        u = generator(q)
        kg = prod(p-1 for p in K)
        D = kg*((q-1)//4)
        for d in range(2, 30):
            A, B, stable = bits(K, q, d)
            if not A:
                continue
            l = next(v for v in range(2*q*d+1, 1000*q*d, 2*q*d) if prime(v))
            g = generator(l)
            w = pow(g, (l-1)//d, l)
            zeta = pow(g, (l-1)//q, l)
            assert pow(zeta, q, l) == 1 and zeta != 1
            factors = divisors(K)
            def phi(x):
                y = 1
                for e, mu in factors:
                    y = y*pow(pow(x, e, l)-1, mu, l) % l
                return y
            def R(j):
                y = pow(w, -(D//2), l)
                for i in range(j, q-1, 4):
                    h = pow(u, i, q)
                    y = y*phi(w*pow(zeta, h, l) % l) % l
                return y
            values = [R(j) for j in range(4)]
            assert pow(prod(values), (l-1)//2, l) == 1
            counts[0] += 1
            if not stable:
                continue
            predicted = 1
            for e in B:
                v = pow(w, e, l)
                if v == 1:
                    predicted *= q
                else:
                    predicted *= pow(v, -(q-1)//2, l)*(1-pow(v,q,l))*pow(1-v,-1,l)
                predicted %= l
            power = pow(q, int(0 in B), l)
            assert predicted in (power, l-power)
            assert all(pow(x*y*predicted, (l-1)//2, l) == 1
                       for x,y in zip(values, values[1:]+values[:1]))
            counts[1] += 1
            counts[2] += int(bool(B) and q % d not in (1, d-1))
            counts[3] += int(predicted == l-power)
    assert all(counts[:3])
    print('Explicit root tests [A, A+B, nonempty B outside neighbors, negative sign]', counts)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    example(2, 3, 3911, 489, 9, 73, -1)
    example(1, 3, 12409, 3102, 15, 359, 1)
    automatic()
    references()

