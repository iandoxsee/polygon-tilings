"""Exact rational checks for sparse-products.md. Run with Python 3.10+."""
from fractions import Fraction as F
from math import isqrt
from singleton_audit import candidates, binary
A = (2, 3, 4, 5, 7, 10, 12)
edges = sorted({F(i, a) for a in A for i in range(a+1)})
support = [(x, y) for x, y in zip(edges, edges[1:])
           if sum(int(x*a) for a in A) % 2]
p = sum(y-x for x, y in support)
assert p == F(2, 15)
r = 2*p*(1-p)
assert r == F(52, 225)
print('initial and one-prime limiting weights', p, r)
print('two primes', 2*r*(1-r))
residual = []
old = list(candidates())
for P,Q in old:
    assert abs(Q) in (3,4,5,7,8,9)
    den = 10**12
    b = isqrt((P*P-4*Q)*den**2)
    w = binary((P+F(b,den))/2)[0]
    W = binary((P+F(b+1,den))/2)[1]
    l,L = binary(F(abs(Q)))
    assert 2*w > r
    if l*l > 4*r*W-r*r:
        continue
    assert L*L < 4*r*w-r*r
    residual.append((P,Q))
print('half threshold', len(old), 'to', len(residual), sorted(residual))
assert sorted(residual) == [(8,-3),(8,3),(10,3)]
