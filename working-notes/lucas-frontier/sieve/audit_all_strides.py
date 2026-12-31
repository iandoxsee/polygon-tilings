"""Finite diagnostics for all-strides.md. Requires SymPy. No asymptotic inference."""
from collections import Counter
from math import gcd
from sympy import cyclotomic_poly, factorint, primitive_root

# Bit i is the coefficient of X^i, or entry i of a binary vector.
def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def coprime(a, b):
    while b:
        a, b = b, rem(a, b)
    return a == 1

def fourier():
    boxes = endpoints = 0
    for g in range(1, 256, 2):
        coeff = cyclotomic_poly(g, polys=True).all_coeffs()
        phi = sum((int(c) % 2) << i for i, c in enumerate(reversed(coeff)))
        # Omit one varying last digit per fiber. Test every subset at once by rank.
        for seed in range(3):
            keep = list(range(g))
            for p, e in factorint(g).items():
                h = p**(e-1)
                keep = [x for x in keep if x//h % p != ((x % h)**2 + seed) % p]
            assert rank(rem(1 << x, phi) for x in keep) == len(keep) == len(coeff)-1
            boxes += 1
        if g % 3 == 0:
            for b in (g//3, 2*g//3):
                for k in range(g):
                    poly = 1 ^ (1 << k) ^ (1 << b) ^ (1 << ((b-k) % g))
                    assert coprime(poly, phi) == (k not in (0,b))
                    endpoints += 1
    print('digit boxes:', boxes, 'opposite endpoint tests:', endpoints)

def projected(n):
    G = [x for x in range(1, n//2+1) if gcd(x,n) == 1]
    fold = lambda x: min(x % n, -x % n)
    factors = factorint(n)
    filters = []
    for p,e in factors.items():
        P = p**e
        for r in factorint(P-P//p):
            if r == 2:
                continue
            a = pow(int(primitive_root(P)), (P-P//p)//r, P)
            u = n//P
            h = fold(1 + u*((a-1)*pow(u,-1,P) % P))
            generators = [fold(pow(h,j,n)) for j in range(1,r)]
            assert len(set(generators)) == r-1
            for l in range(1,10):
                assert max(Counter(fold(l*z) for z in generators).values()) <= 2*l
            filters.append(h)
    if not filters:
        return
    q = max(factors)
    m = n//q**factors[q]
    moduli = [1] + ([m] if 1 < m <= q+1 else [])
    for D in ({1}, {a for a in G if fold(a*a)==1}):
        for power in (1,2):
            mask = set(D)
            for h in filters:
                mask |= {fold(a*h**power) for a in mask}
            assert len(mask) == len(D)*2**len(filters)
            # Coordinates are folded units. Masks are translates of indicator rows.
            rows = {x: sum(1 << (fold(x*a)-1) for a in mask) for x in G}
            translate = [[rows[fold(i*x)] for x in G] for i in G]
            result = []
            for ref in (0, n//3, n//6):
                for t in {1, n//8, n//4, n//2-1}:
                    word = (1 << t) ^ (1 << ref)
                    if len({word >> (x-1) & 1 for x in G}) < 2:
                        continue
                    table = [sum(((w & word).bit_count()%2) << j
                                 for j,w in enumerate(row)) for row in translate]
                    for M in moduli:
                        # Within each inertia fiber subtract the first row.
                        first = {}
                        W = [row ^ first.setdefault(min(i%M,-i%M),row)
                             for i,row in zip(G,table)]
                        result.append((M>1, rank(W)))
            if power == 1:
                original = result
            else:
                assert result == original
                yield from result

if __name__ == '__main__':
    fourier()
    samples = [pair for n in range(13,201,2) for pair in projected(n)]
    print('rank comparisons:',len(samples), 'inertia:',sum(b for b,_ in samples),
          'rank zero:',sum(r==0 for _,r in samples))
