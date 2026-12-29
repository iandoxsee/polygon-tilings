"""Exact tests for density-one.md. Place next to check.py and run in Python 3.10+."""
from collections import Counter
from math import gcd, prod
from check import jac, primes, endpoints, parameters, reference

counts = Counter()


def prime_factors(h):
    return [p for p in primes(h) if h % p == 0]


def powers(r):
    ps = prime_factors(r-1)
    g = next(g for g in range(2, r) if all(pow(g, (r-1)//p, r) != 1 for p in ps))
    return [pow(g, i, r) for i in range(r-1)]


def multiplicity(poly):
    # Count factors X+1 by binary division.
    if not poly:
        return None
    n = 0
    while poly.bit_count() % 2 == 0:
        q, e = poly, 1
        while e < poly.bit_length():
            q ^= q >> e
            e *= 2
        q >>= 1
        assert q ^ (q << 1) == poly
        n += 1
        poly = q
    return n


def polynomial(seq):
    return sum(v << i for i, v in enumerate(seq))


def check_case(P,Q,a):
    b,v = parameters(P,Q,a)
    rho = int(v%4 == 2 and Q%2 == 0)
    den = reference(P,Q,v)+((2,) if v>0 else ())
    cuts = endpoints(b,v,500)
    for r in primes(500):
        if r%12 != 1 or not (cuts[r]+rho)%2:
            continue
        B = (r-1)&-(r-1)
        xx = powers(r)
        def H(x):
            h = x if x%2 else x+r
            t = sum(h*k//r for j in [cuts[r]]+[r//d for d in den] for k in range(1,j+1))
            return (t + rho*jac(2**x-1,2**r-1))%2
        bits = {x:H(x) for x in xx}
        assert all(bits[x]^bits[r-x] == 1 for x in xx)
        assert multiplicity(polynomial(bits[x] for x in xx)) == B//2-1
        counts["polar tables"] += 1
        counts["with Jacobi term"] += rho
        for D in (1,3,5,7,9,11,13,15,21,25,27,35,45,63,81,99,105,143,165,225,315,1155):
            if D%r == 0:
                continue
            qs = prime_factors(D)
            S = sum(gcd(B,xx.index(l%r)) for l in qs)
            ts = [D//e for e in range(1, D+1) if prod(qs)%e==0]
            tr = [sum(bits[t*x%r] for t in ts)%2 for x in xx]
            for C in (0,1):
                poly = polynomial(v^C for v in tr)
                mult = multiplicity(poly)
                if S<B//2:
                    assert mult == B//2-1+S
                    assert poly.bit_count() >= 2**mult.bit_count()
                    counts["surviving bounds"] += 1
                else:
                    assert mult is None or mult>=B-1
                    counts["high multiplicity"] += 1
            if rho:
                for x in xx[:6]:
                    # Coprime factors can be inverted modulo 2^r-1.
                    n = 2**r-1
                    def phi_at(c):
                        out = 1
                        for t in ts:
                            sign = (-1)**sum((D//t)%q==0 for q in qs)
                            out = out*pow(pow(2,t*c,n)-1,sign,n)%n
                        return out
                    assert jac(phi_at(x),n)==sum(jac(pow(2,t*x,n)-1,n) for t in ts)%2
                    counts["Jacobi factorizations"] += 1


for z in range(1, 2**16):
    m = multiplicity(z)
    assert z.bit_count()>=2**m.bit_count()
    counts["binary polynomials"] += 1

for P,Q in [(1,2),(1,3),(3,4),(2,3),(4,5),(1,5)]:
    for a in range(3):
        check_case(P,Q,a)
print(dict(counts))


def illustration():
    r, B = 193,64
    xx = powers(r)
    b,v = parameters(1,2,0)
    cut = endpoints(b,v,r)[r]
    assert cut==74 and xx[1]==5
    def bit(x):
        h = x if x%2 else x+r
        return (sum(h*k//r for k in range(1,cut+1)) + jac(2**x-1,2**r-1))%2
    bits = {x:bit(x) for x in xx}
    print('D S V bound zeros ones')
    for D in (1,5,7,35,105,1155,15015):
        S = sum(gcd(B,xx.index(l%r)) for l in prime_factors(D))
        V = B//2-1+S
        ts = [t for t in range(1,D+1) if D%t==0]
        ones = sum(sum(bits[t*x%r] for t in ts)%2 for x in xx)
        print(D,S,V,2**V.bit_count(),r-1-ones,ones)


illustration()
