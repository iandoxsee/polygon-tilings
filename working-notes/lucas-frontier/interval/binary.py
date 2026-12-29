"""Cross-check binary.md and tower.md using Python 3.10+ and SymPy."""
from math import gcd, isqrt
from sympy import primerange, primitive_root, factorint


# Bit i represents the coefficient of Z^i in F_2[Z].
def divide(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        d = a.bit_length() - b.bit_length()
        q ^= 1 << d
        a ^= b << d
    return q, a


def poly_gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return a


def mult(a, cap):
    for i in range(cap):
        a, rem = divide(a, 3)
        if rem:
            return i
    return cap


def pack(bits):
    return sum(int(b) << i for i, b in enumerate(bits))


def survives(P, Q, n, p):
    # Every old divisor is supported on U_(n/p) by strong divisibility.
    a, b = 0, 1
    for i in range(1, n+1):
        a, b = b, P*b-Q*a
        if i == n//p:
            old = a*(P*P-4*Q)
    while (d := gcd(a, old)) > 1:
        a //= d
    return isqrt(a)**2 != a


def check():
    cuts = periods = projections = terms = 0
    levels = []
    for p in primerange(5, 1501):
        N = (p-1)//2
        h = N & -N
        g = int(primitive_root(p))
        if g % 2 == 0:
            g += p
        xs = [pow(g, i, p) for i in range(N)]
        ex = {min(x, p-x): i for i, x in enumerate(xs)}
        w = gcd(h, ex[2])
        S = [int(4*min(x, p-x) > p) for x in xs]
        E = [(g*x % p ^ x) & 1 for x in xs]
        assert mult(pack(E), h) == 0
        assert mult(pack(S), h) == (h if pow(2, N//h, p) == 1 else w-1)

        if p <= 251:
            # Add one j at a time. Compare every prefix with the direct floors.
            C = D = 0
            modulus = (1 << N) + 1
            for j in range(1, N+1):
                cuts += 1
                C ^= divide(pack(E) << ((-ex[j]) % N), modulus)[1]
                D ^= pack((j*x*g//p - j*x//p) % 2 for x in xs)
                assert C == D
                W, rem = divide(modulus, poly_gcd(modulus, C))
                assert not rem
                for i in range(N):
                    periods += 1
                    rot = (D >> i) | ((D % (1 << i)) << (N-i))
                    assert (D == rot) == (divide((1 << i) ^ 1, W)[1] == 0)

        if 4*w > h:
            continue
        levels.append(p)
        A = [sum(S[i::h]) % 2 for i in range(h)]
        B = [sum(E[i::h]) % 2 for i in range(h)]
        R = [A[i] ^ A[(i+1) % h] for i in range(h)]
        e = [B[i] ^ B[(i+h//2) % h] for i in range(h)]
        corr = pack(sum(R[j]*e[(j+i) % h] for j in range(h)) % 2 for i in range(h))
        assert corr and mult(corr, h) == w+h//2
        projections += 1
        if p > 512:
            continue
        for Q in range(1, 152, 2):
            if any(k % 2 and l != p and ex[min(l % p, p-l % p)] % h == 0
                   for l, k in factorint(Q).items()):
                continue
            for P in range(4, 129, 4):
                if gcd(P, Q) != 1 or P*P <= 4*Q:
                    continue
                n = p
                while n <= 512:
                    assert survives(P, Q, n, p), (P, Q, n)
                    terms += 1
                    n *= p
    print("prefixes", cuts, "period comparisons", periods)
    print("projections", projections, "levels", levels)
    print("direct Lucas checks", terms)


if __name__ == "__main__":
    check()
