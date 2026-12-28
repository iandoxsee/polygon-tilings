"""Exact checks of the missing-prime extension. Python 3.10+, SymPy."""
from math import gcd, isqrt, prod
from sympy import jacobi_symbol, factorint
from collections import Counter

counts = Counter()


def hypotheses(m, D):
    if m % 2 == 0 or m < 5:
        return
    ell = D // gcd(m, D)
    if ell < 3 or len(factorint(ell)) != 1:
        return
    powers = set()
    t = 1
    while t not in powers:
        powers.update((t, -t % m))
        t = t * ell % m
    if 2 in powers or 3 in powers:
        return ell


def fibers(m, D):
    ell = hypotheses(m, D)
    assert ell
    L = m * ell
    nodes = [j for j in range(1,L//2+1) if gcd(j,L) == 1]
    negative = [j for j in nodes if jacobi_symbol(j,D) == -1]
    above = {j: [] for j in range(1,m//2+1) if gcd(j,m) == 1}
    for j in nodes:
        above[min(j % m,-j % m)].append(j)
    inv = pow(ell,-1,m)
    for x in [1,5,7,9,11,13,17,19,m,3*m]:
        if x % ell == 0:
            continue
        for u in range(1,90,2):
            if gcd(u,L) > 1 or jacobi_symbol(u,D) != 1:
                continue

            def bit(j, v=x, level=L):
                return (j*v*u//level - j*v//level) % 2

            assert sum(bit(j) for j in negative) % 2 == 0
            for i, js in above.items():
                lhs = sum(bit(j) for j in js) % 2
                rhs = 0 if x % m == 0 else (bit(i,x,m) + bit(i,x*inv,m)) % 2
                assert lhs == rhs
                counts['fiber signs'] += 1
            counts['character signs'] += 1


for m, D in [(35,21), (77,21), (77,5), (91,21), (385,33), (385,21), (455,21)]:
    fibers(m,D)

for D in range(5,118,4):
    if max(factorint(D).values()) > 1:
        continue
    ns = []
    for n in range(5,501,2):
        m = prod(factorint(n))
        ell = hypotheses(m, D)
        if ell:
            ns.append((n,ell))
    for h in [1,3]:
        Q = h*h*D
        for P in range(4,121,4):
            if P*P <= 4*Q or gcd(P,Q) > 1:
                continue
            U = [0,1]
            for i in range(2,501):
                U.append(P*U[-1] - Q*U[-2])
            for n, ell in ns:
                a = U[n]
                for b in [P*P - 4*Q] + [U[n//p] for p in factorint(n)]:
                    while (g := gcd(a,b)) > 1:
                        a //= g
                assert a != isqrt(a)**2, (P,Q,n,a)
                counts['missing 3' if ell == 3 else 'other missing prime'] += 1
                if n%3 == 0:
                    counts['index divisible by three'] += 1
                if len(factorint(n)) == 1:
                    counts['one prime in index'] += 1
                if n != prod(factorint(n)):
                    counts['nonsquarefree index'] += 1

# Check both branches of the prime-level coset and the period test directly.
for p in (5,7,11,13,17,19,23,29,31,37,41,43,47):
    def F(x):
        x += (1-x%2)*p
        return sum(j*x//p for j in range(p//4+1,p//2+1))%2
    for s in (2,3):
        assert any((F(s*x)+F(x)+F(s))%2 for x in range(1,p))
        counts['prime periods excluded'] += 1
    for ell in (5,13,17,29,37):
        if ell==p:
            continue
        L = p*ell
        for D in ([ell,p*ell] if p%4==1 else [ell]):
            js = [j for j in range(1,L//2+1) if gcd(j,L)==1]
            neg = [j for j in js if jacobi_symbol(j,D)==-1]
            for u in range(1,2*L,2):
                if gcd(u,L)!=1 or (D==ell and u%ell!=1) or jacobi_symbol(u,D)!=1:
                    continue
                assert not sum(j*u//L for j in neg)%2
                assert not sum(j*u//L for j in js)%2
                counts['prime coset'] += 1

print(dict(counts))
