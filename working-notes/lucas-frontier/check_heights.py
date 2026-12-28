"""Exact checks of the reductions in heights.md. Requires Python 3.10+ and SymPy."""
from fractions import Fraction
from math import gcd, isqrt, prod
from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, totient

X = Symbol("X")
limit = 108
rad = {n: prod(factorint(n)) for n in range(2, limit + 1)}
pairs = [(n, next(k for k in divisors(n) if k > 1 and
                   rad[k] == rad[n] and totient(k) >= 4))
         for n in rad if totient(n) >= 4]
# If X^(-d) Phi_k(X) has coefficients a_j at X^j, the trace
# polynomial is a_0 + sum_{j=1}^d a_j (X^j+X^(-j)).
coeff = {}
for k in sorted({k for _, k in pairs}):
    f = Poly(cyclotomic_poly(k, X), X)
    d = f.degree() // 2
    coeff[k] = [int(f.nth(i)) for i in range(d, 2*d+1)]
    assert max(map(abs, coeff[k])) <= (k+1) ** (2 ** len(factorint(k)))

def square(n):
    return isqrt(n)**2 == n

count = negative = exceptions = odd_degree = 0
for P in range(-9, 10):
    for Q in range(-10, 11):
        if not P*Q or gcd(P,Q) != 1 or P*P in (Q, 2*Q, 3*Q, 4*Q):
            continue
        U, V = [0, 1], [2, P]
        for j in range(2, 2*limit+1):
            U.append(P*U[-1]-Q*U[-2])
            V.append(P*V[-1]-Q*V[-2])
        A = {}
        old = abs(P*P-4*Q)
        for n in range(2, limit+1):
            small = prod(A[j] for j in divisors(n) if 1 < j < n)
            A[n], remainder = divmod(U[n], small)
            assert remainder == 0 and A[n]
            new = abs(U[n])
            while (g := gcd(new, old)) > 1:
                new //= g
            if square(new):
                exceptions += 1
                assert any(square(abs(A[n])//b) for b in divisors(rad[n])
                           if A[n] % b == 0)
            old *= abs(U[n])
        for n,k in pairs:
            t = n//k
            x = Fraction(V[2*t], Q**t)
            assert x.denominator == abs(Q)**t
            a = coeff[k]
            d = len(a)-1
            c, v, w = a[0], Fraction(2), x
            for j in range(1, d+1):
                c += a[j]*w
                v, w = w, x*w-v
            assert c * Q**(t*d) == A[n]
            e = d % 2
            assert c*(x+2)**e == A[n] * Fraction(V[t]**e, Q**(t*((d+e)//2)))**2
            count += 1
            odd_degree += e
            negative += P*P < 4*Q

print("Trace and twist identities:", count)
print("Negative discriminant:", negative)
print("Odd degree requiring correction:", odd_degree)
print("Failures tested against (1), including small indices:", exceptions)
