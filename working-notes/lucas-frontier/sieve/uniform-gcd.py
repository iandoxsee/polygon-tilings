"""Sample local checks for uniform-gcd.md. Python 3.10+ with SymPy."""
from fractions import Fraction
from functools import cache
from math import prod, gcd
from sympy import Poly, cyclotomic_poly, divisors, factorint, mobius, symbols, totient

X = symbols("X")


def lehmer(A, Q, n):
    terms = [0,1]
    for i in range(2,n+1):
        terms.append((A if i%2 else 1)*terms[-1]-Q*terms[-2])
    return terms


@cache
def trace_polynomial(r):
    # Collect reciprocal terms of z^{-d} Phi_r(z) as z^i + z^{-i}.
    f = Poly(cyclotomic_poly(r, X), X)
    d = int(totient(r)) // 2
    trace = [Poly(2, X), Poly(X, X)]
    for _ in range(2,d+1):
        trace.append(trace[1]*trace[-1]-trace[-2])
    out = Poly(f.nth(d), X)
    for i in range(1,d+1):
        out += trace[i]*f.nth(d+i)
    disc = abs(int(out.discriminant()))
    assert disc and all(r%p == 0 for p in factorint(disc))
    return out


def run():
    for j in range(1,31):
        Q = 3**j
        A = (5*Q*Q+6*Q+1)//4
        assert gcd(A,Q) == 1 and A>4*Q
        assert lehmer(A,Q,5)[5] == ((5*Q*Q-1)//4)**2
    print("Totient-four controls:",30)
    for j in range(3,31):
        Q=3**j
        assert lehmer(((Q+1)//2)**2,Q,3)[3]==((Q-1)//2)**2
        assert lehmer(1+2**j,1,3)[3]==2**j
    small=0
    for A in range(-11,20):
        for Q in range(-8,10):
            if not A*Q or gcd(A,Q)!=1:
                continue
            terms=lehmer(A,Q,12)
            if not all(terms[1:]):
                continue
            expected={3:A-Q,4:A-2*Q,6:A-3*Q,5:A*A-3*A*Q+Q*Q,
                      8:A*A-4*A*Q+2*Q*Q,10:A*A-5*A*Q+5*Q*Q,
                      12:A*A-4*A*Q+Q*Q}
            for n,v in expected.items():
                assert prod(Fraction(terms[d])**int(mobius(n//d))
                            for d in divisors(n))==v
                small+=1
    print("Small-totient identities:",small)
    formulas = valuations = 0
    for A,Q in [(1,2),(1,8),(4,-1),(9,1),(4,5),(11,-2),(-3,7),(5,2),(-7,-3)]:
        terms = lehmer(A,Q,40)
        assert gcd(A,Q) == 1 and all(terms[1:])
        for n in range(3,41):
            if totient(n)<6:
                continue
            B = Fraction(1)
            for i in divisors(n):
                B *= Fraction(terms[i])**int(mobius(n//i))
            assert B.denominator == 1
            R = prod(factorint(n))
            for r in divisors(n):
                if r%R or totient(r)<6:
                    continue
                c = trace_polynomial(r)
                t = n//r
                z = Fraction(A,Q)-2
                y,x = 2,z
                for _ in range(1,t):
                    y,x = x,z*x-y
                assert B == Q**(t*c.degree())*c.eval(x)
                formulas += 1
            for p,v in factorint(abs(B.numerator)).items():
                if (2*n*Q)%p:
                    assert (A*(A-4*Q))%p and all(u%p for u in terms[1:n])
                    assert terms[n]%p**v == 0 and terms[n]%p**(v+1)
                    valuations += 1
    print("Trace products, different conductors, new valuations:",
          formulas,trace_polynomial.cache_info().currsize,valuations)


if __name__ == "__main__":
    run()
