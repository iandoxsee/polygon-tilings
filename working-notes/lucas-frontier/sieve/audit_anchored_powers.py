"""Run with Python 3 and SymPy. Exact elimination plus finite checks."""
from math import gcd
from sympy import (symbols, Rational, cancel, fraction, together, factorint,
                   resultant, primerange, n_order)

w = symbols('w')


def moments(x):
    y = x*(x+1)*(2*x+1)/6
    return y, y*(3*x*x+3*x-1)/5, y*(3*x**4+6*x**3-3*x+1)/7


def factors(v):
    return set(factorint(abs(int(v))))


def numerator(g):
    n, d = fraction(together(cancel(g)))
    assert d.is_Integer and factors(d) <= {2, 3, 5, 7}
    return n


for z in [1, 2]:
    s = Rational(z-3, 6)
    A, B, C = [cancel((a-b)/w) for a, b in zip(moments(w+s), moments(s))]
    v = A.subs(w, -w)
    normalized = w*(w*w-1)*(36*w*w-1 if z == 1 else 1)
    F = numerator((B*v**2 - B.subs(w,-w)*A**2) / normalized)
    G = numerator((C*v**3 - C.subs(w,-w)*A**3) / normalized)
    rows = [(numerator(A), numerator(B)), (numerator(A), numerator(C)), (F,G)]
    for X,Y in rows:
        R = resultant(X,Y,w)
        assert R and R.is_Integer and max(factors(R)) <= 73
        print(z, sorted(factors(R)))

# Test set equality on opposite pairs directly at the larger prime.
n = 0
for q in primerange(79, 600):
    h = q//2
    for p in primerange(7, q//6+1):
        for d in (3,6):
            s = q//d
            def interval(k):
                return set(range(min(s,k)+1, max(s,k)+1))
            sets = {frozenset(interval(k)): k for k in range(h+1)}
            for j in range(h+1):
                image = frozenset(min(u*p % q, -u*p % q) for u in interval(j))
                if image in sets:
                    assert j == s == sets[image]
                n += 1
print("prime comparisons", n)

# At higher levels generate all possible endpoints above the known first digit.
n = 0
for t,i in [(7,2),(7,3),(7,4),(11,3),(13,3),(19,2),(19,3),(31,2)]:
    T = t**i
    for d in (3,6):
        s = T//d
        allowed = {t//d, t-1-t//d}
        stats = {}
        k, count, val = 0, 0, 0
        for k in range(T//2+1):
            if k%t:
                count += 1
                val += k*k
            if k%t in allowed:
                stats[k] = (count,val)
        c,u = stats[s]
        for D,(a,x) in stats.items():
            for J,(b,y) in stats.items():
                if abs(a-c) != abs(b-c) or D == J == s:
                    continue
                for r in range(2,t-1):
                    if pow(r,2,t) == 1:
                        continue
                    # Compare only modulo the first relevant power of t.
                    e = abs(D-s)
                    modulus = t
                    while e and e%t == 0:
                        e //= t
                        modulus *= t
                    assert (abs(x-u) - r*r*abs(y-u)) % modulus
                    n += 1
print("higher moment comparisons", n)

# All four reflections in the two q-power folds, with an exhaustive range for K mod p.
n = 0
for p,q in [(7,79),(11,79),(13,83),(19,163),(67,419)]:
    for a in range(1,6):
        for b in range(1,5):
            T = q**b
            N = p**a*T
            for d in (3,6):
                R = N//d
                for K in [R%T + T*j for j in range(p)]:
                    if K//p%T in {R//p%T,(-1-R//p)%T}:
                        assert (K-R)%(p*T) == 0
                    n += 1
print("reflection checks", n)
for t in (19,163):
    for a in range(1,6):
        h = (t-1)//2*t**(a-1)
        assert h%2 == 1 and pow(2,int(n_order(2,h))//2,h) == h-1
assert n_order(19,163)==162

# Verify the descended suffix and its complementary projection.
for p,q in [(7,79),(19,163),(67,419)]:
    for c in range(2,6):
        M = 2**(c-1)*p*q
        projected = set()
        for j in range(1,M//2):
            if gcd(j,M)>1:
                continue
            assert (3*j>M)==(2*M<6*(M-j)<4*M)
            if 3*j<M:
                projected ^= {min(j%q, -j%q)}
        expected = set()
        for divisor in (1,2,p,2*p):
            for j in range(1,q//3+1):
                expected ^= {min(j*divisor%q, -j*divisor%q)}
        assert projected==expected
print("binary descent examples",12)
