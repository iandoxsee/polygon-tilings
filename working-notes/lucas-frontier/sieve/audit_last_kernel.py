"""Floor-sum and projection checks of last-kernel.md, standard Python 3.9+."""
from math import gcd, isqrt


def primes(n):
    return [p for p in range(3, n+1, 2) if all(p % j for j in range(3, isqrt(p)+1, 2))]


def digits(p, a):
    N = p**a
    W = N//p
    def F(t):
        return sum(t*i//N for i in range(N//4+1, N//2+1) if i % p) % 2
    c = sum(range(1, p//2+1)) % 2
    witness = False
    for t in range(2, 2*p, 2):
        x, y = 1+t*W, 1-t*W
        C = sum(p < 4*(t*j % p) < 3*p for j in range(1, p//4+1)) % 2
        assert F(x) ^ F(y) == C
        assert F(2*x) ^ F(2*y) == c
        witness |= bool(C ^ c)
    assert witness
    return p-1


def projection(p, a, M, S):
    N = p**a
    m = N*M
    assert M % p and all(m % l for l in S)
    shifts = [1, 2]
    for l in S:
        shifts += [l*d for d in shifts]
    projected = shifts[:]
    for q in primes(M):
        if M % q == 0:
            projected += [q*d for d in projected]
    full = [j for j in range(m//4+1, m//2+1) if gcd(j, m) == 1]
    short = [j for j in range(N//4+1, N//2+1) if j % p]
    def value(x, u, Y, sh):
        return sum(j*x*u*d//N - j*x*d//N for d in sh for j in Y) % 2
    for u in range(3, 2*N, 2):
        if gcd(u, m) > 1:
            continue
        left = value(1, u, full, shifts)
        right = value(1, u, short, projected)
        assert left == right
        if left:
            return True
    return False


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    count = sum(digits(p, a) for p in primes(139) for a in range(2, 6) if p**a <= 45000)
    print('Symmetric floor counts:', count)
    checks = 0
    for p in primes(19):
        for M in (1, 3, 5, 7, 9, 11, 15, 21, 25):
            if M % p == 0:
                continue
            for S in ((), (3,), (5,), (3, 5), (7, 11)):
                if any((p*M) % l == 0 for l in S):
                    continue
                extra = list(S) + [q for q in primes(M) if M % q == 0]
                if any(pow(l, p-1, p*p) == 1 for l in extra):
                    continue
                assert projection(p, 2, M, S), (p, M, S)
                checks += 1
    print('Direct positive projections:', checks)
