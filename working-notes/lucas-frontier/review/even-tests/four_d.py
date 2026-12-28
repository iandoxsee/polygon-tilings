"""Check recurrences for the 4d shear and the two sign contributions."""
from math import gcd, isqrt
from sympy import kronecker_symbol, divisors, factorint
from collections import Counter

def recurrence(P, Q, limit):
    U = [0, 1]
    for _ in range(2, limit + 1):
        U.append(P * U[-1] - Q * U[-2])
    return U


def new_part(P, Q, n, U):
    a = abs(U[n])
    assert a
    for old in [P * P - 4 * Q] + U[1:n]:
        while (g := gcd(a, old)) > 1:
            a //= g
    return a


counts = Counter()
for D in range(3, 128, 4):
    if any(D % (r*r) == 0 for r in range(2, isqrt(D) + 1)):
        continue
    for h in (1, 3, 5):
        Q = h*h*D
        for P in range(4, 193, 4):
            if gcd(P, Q) > 1 or P*P <= 4*Q:
                continue
            U = recurrence(P, Q, 400)
            for n in range(8*D, 401, 8*D):
                a = new_part(P, Q, n, U)
                assert a != isqrt(a)**2, (P, Q, n)
                counts["odd" if n % 2 else "even"] += 1
print("Nonsquare-coefficient tests passed", dict(counts))


samples = 0
for d in range(3, 110, 2):
    if max(factorint(d).values()) > 1:
        continue
    for D in divisors(d):
        if D % 4 != 3:
            continue
        for b in range(4, 8):
            z = 1 << (b-1)
            rates = [r for v in divisors(d) for A in (z, z//4) if A > 4
                     for r in (z*A*v, 16*z*v//A)]
            assert min(rates) == 16 and rates.count(16) == 1
            M = 2*z*d
            fibers = {}
            for j in range(1, M//2, 2):
                if gcd(j, d) == 1:
                    a = min(j % (4*d), -j % (4*d))
                    fibers.setdefault(a, []).append(j)
            neg = [a for a in fibers if kronecker_symbol(4*D, a) == -1]
            assert len(neg)*2 == len(fibers)
            for x in list(range(1, 22, 2)) + [d, 3*d, D]:
                for t in range(1, 9):
                    u = 1 + 4*d*t
                    bits = {a: sum(x*j*u//M - x*j//M for j in js) % 2
                            for a, js in fibers.items()}
                    assert set(bits.values()) == {t % 2}
                    local = 0
                    if len(factorint(d)) == 1:
                        local = sum(x*j*u//(2*z) - x*j//(2*z) for j in range(1, z, 2))
                        assert local % 2 == t % 2
                    assert (sum(bits[a] for a in neg) + local) % 2 == 0
                    samples += 1
print("Sign tests passed", samples)
