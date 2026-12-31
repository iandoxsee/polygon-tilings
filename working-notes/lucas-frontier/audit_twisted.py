"""Direct finite check of twisted-quarter.md using only the Lucas recurrence."""
from math import gcd, isqrt, prod
from sympy import factorint

def audit():
    total = pairs = repeated = even_kernel = returning = 0
    for P in range(2, 64, 4):
        for B in range(3, 200, 4):
            if gcd(P, B) != 1:
                continue
            A = P*P//4+B
            fac = factorint(A*B)
            D = prod(p for p, e in fac.items() if p != 2 and e%2)
            step = 8*D
            if step > 5000:
                continue
            pairs += 1
            U = [0, 1]
            for j in range(2, 5001):
                U.append(P*U[-1] + B*U[-2])
            for n in range(step, 5001, step):
                f = factorint(n)
                new = U[n]
                # Every earlier rank dividing n occurs at some n/p.
                for old in [4*A] + [U[n//p] for p in f]:
                    while (g := gcd(new, old)) > 1:
                        new //= g
                assert isqrt(new)**2 != new, (P, -B, n)
                total += 1
                repeated += any(e > 1 for p, e in f.items() if p != 2)
                even_kernel += fac[2]%2
                q = max(f)
                if q > 2:
                    h = n // (q**f[q])
                    returning += U[h]%q == 0 and all(U[h//r]%q for r in factorint(h))
    print(dict(pairs=pairs, total=total, repeated=repeated,
               even_kernel=even_kernel, returning=returning))

if __name__ == '__main__':
    audit()
