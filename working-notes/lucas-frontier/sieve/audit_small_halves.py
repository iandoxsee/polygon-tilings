"""Finite base and exact spot checks for mixed-binary.md. Run with Python 3."""
from math import gcd, isqrt


def folded(p, b):
    B = 2**b
    N = B*p
    whole = (1 << (B//4))-1
    vectors = {0: 0}
    runs = [0]
    for j in range(1, N//2):
        v = runs[-1]
        if j % 2 and j % p:
            v ^= 1 << (min(j % B, -j % B)//2)
            vectors[j] = v
        runs.append(v)
    result = []
    for d in (0, 3, 6):
        ref = runs[N//d] if d else 0  # integer endpoints are nonunits
        good = [j for j, v in vectors.items() if v ^ ref in (0, whole)]
        assert good == ([0, N//2-1] if not d else [max(j for j in vectors if d*j < N)])
        result.append(good)
    return result


def arithmetic(n):
    count = 0
    for Q in range(2, (n-1)//13 + 1):
        for P in range(1, isqrt(4*Q-1)+1):
            if gcd(P, Q) != 1 or P*P % Q == 0:
                continue
            u, v = 0, 1
            avoid = 4*Q-P*P
            for _ in range(1, n):
                avoid *= v
                u, v = v, P*v-Q*u
            r = abs(v)
            assert r
            while (g := gcd(avoid, r)) > 1:
                r //= g
            assert isqrt(r)**2 != r, (n, P, Q)
            count += 1
    return count


def powers(p, a, b):
    f = p**a
    M = f << (b-1)
    # Sum the descended masks over positions in each opposite pair mod f.
    def mask(j, odd):
        if odd:
            return 3*j < M
        return M < 10*j < 3*M if p == 3 else 6*j < M
    for odd in (True, False):
        Y = [0]*f
        for j in range(1, M//2, 2):
            if j % p and mask(j, odd):
                Y[min(j % f, -j % f)] ^= 1
        assert any(Y[j] != Y[min(2*j % f, -2*j % f)]
                   for j in range(1, f//2+1) if j % p)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for p in (3, 5):
        print(p, folded(p, 5))
        for b in range(6, 14):
            folded(p, b)
        print('small arithmetic', sum(arithmetic(p << b) for b in range(2, 6)))
        for a in range(2, 6):
            for b in range(2, 10):
                powers(p, a, b)
