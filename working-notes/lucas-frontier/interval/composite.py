"""Direct embeddings at composite levels. Python 3.10+, SymPy."""
from math import gcd, isqrt, prod
from sympy import factorint, primerange, primitive_root
from binary import mult, pack


def witness(P, Q, n, primes):
    sample = {n//r for r in primes}
    x, y = 0, 1
    old = P*P - 4*Q
    for j in range(1, n+1):
        x, y = y, P*y-Q*x
        if j in sample:
            old *= x
    while (z := gcd(x, old)) > 1:
        x //= z
    return isqrt(x)**2 != x


def check():
    masks = signs = terms = 0
    branches = [0, 0, 0]
    for p in primerange(5, 258):
        N = (p-1)//2
        h = N & -N
        if h < 4:
            continue
        g = int(primitive_root(p))
        g += p if g % 2 == 0 else 0
        ex = {pow(g, i, p): i % h for i in range(2*N)}

        def cost(t):
            return gcd(h, ex[t % p])

        E = [0]*h
        for j in range(1, N+1):
            E[ex[j]] ^= int(j*g % (2*p) > p)
        for d in range(3, 4500//p+1, 2):
            fs = factorint(d)
            if p in fs or prod(fs) != d:
                continue
            v = cost(2) + sum(cost(r) for r in fs)
            if v >= h-1:
                continue
            masks += 1
            m = p*d
            A = [0]*h
            for j in range(1, (m+1)//2):
                if gcd(j, m) == 1:
                    A[ex[j % p]] ^= int(4*j > m)
            assert mult(pack(A), h) == v-1
            R = [A[j] ^ A[j-1] for j in range(h)]
            c = 1
            while v+c < h:
                f = [E[j] ^ E[j-c] for j in range(h)]
                T = pack(sum(bit*f[(j+i) % h] for j, bit in enumerate(R)) % 2
                         for i in range(h))
                assert mult(T, h) == v+c
                signs += 1
                c *= 2
            if m > 1200:
                continue
            for D in {1, 3, 5, 7, 13, 21, 29*41, p, d, m}:
                c = max([1, cost(2) if D%4 == 3 else 1]
                        + [cost(l) for l in factorint(D) if l != p])
                if v+c >= h:
                    continue
                P = 72 if D == 29*41 else 4*(isqrt(4*D)//4 + 1)
                while gcd(P, D) > 1:
                    P += 4
                case = 0 if D in (1, p) else 1 if D%4 == 1 and m%D == 0 else 2
                for n in [m, m*min(fs)]:
                    if n > 2500:
                        continue
                    assert witness(P, D, n, [p, *fs]), (P, D, n)
                    terms += 1
                    branches[case] += 1
    print("projected composite masks", masks, "correlations", signs)
    print("Lucas tests", terms, "H in k / in K only / outside K", branches)


if __name__ == "__main__":
    check()
