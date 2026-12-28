"""Check both probes of a pair by evaluating the original residual (3)."""
from collections import Counter
from functools import cache
from math import gcd, prod
from check import primes, jac, parameters, endpoints, reference, divisors

R = [r for r in primes(2200) if r % 12 == 1 and r > 199]
stats = Counter()


@cache
def phi_at(D, c):
    return (2**(D*c)-1) // prod(phi_at(d, c) for d in divisors(D))


def exercise(P, Q, a, D):
    b, v = parameters(P, Q, a)
    cuts = endpoints(b, v, max(R))
    den = reference(P, Q, v) + ((2,) if v > 0 else ())
    rho = Q % 2 == 0 and v % 4 == 2
    T = [D//e for e in divisors(D)+[D]
         if all(e % (i*i) for i in range(2, e+1))]

    def L(t):
        return [cuts[t]] + [t//q for q in den]

    def residual(r, c, tau):
        w = c + (1-c%2)*r
        def F(h):
            return sum(h*i//r for l in L(r) for i in range(1, l+1))
        lhs = sum(F(t*w) for t in T)
        if rho:
            # Constant reciprocity sign cancels between tests.
            lhs += jac(phi_at(D, c)*phi_at(D, 1), 2**r-1)
        rhs = sum(F(t) + sum(x*y for x,y in zip(L(t), L(r))) for t in T)
        return (lhs + rhs + tau*cuts[r]) % 2

    for r in R:
        for s in R:
            if s <= r or (s-r) % (12*D):
                continue
            c = (s-r)//(12*D)
            if c >= r or (D == 1 and c % 2 == 0):
                continue
            Z = sum(cuts[t*c] for t in T) % 2
            assert Z == sum(gcd(i,D)==1 for i in range(1,cuts[D*c]+1)) % 2
            tau = 1-Z
            diff = residual(r,c,tau) ^ residual(s,c,tau)
            assert diff == (cuts[r] ^ cuts[s]) % 2
            stats['odd' if c%2 else 'even'] += 1
            stats['Jacobi row'] += int(rho)
            stats['one exclusion'] += diff


for P,Q in [(1,2),(1,3),(3,4),(2,3),(4,5),(1,5)]:
    for a in (0,1,2):
        for D in (1,3,5,7,9,15,21,25,35,45,63):
            exercise(P,Q,a,D)
print(dict(stats))
