"""Integer tests for free-prime.md and trace-height.md. Python 3.10+, SymPy."""
from fractions import Fraction
from functools import cache
from math import gcd, prod
from sympy import cyclotomic_poly, divisors, factorint, mobius, Poly, symbols

Z = symbols('Z')


def order_check(limit=3000):
    # x generates the cyclic group of order d. Test every d dividing n.
    full = dropped = old = 0
    for n in range(3,limit+1):
        primes = list(factorint(n))
        R = prod(primes)
        for p in [1]+primes:
            r = R//p
            t = n//r
            for d in divisors(n):
                if d//gcd(d,t) != r:
                    continue
                if p == 1:
                    assert d == n
                    full += 1
                elif d == n:
                    dropped += 1
                else:
                    assert (n//p)%d == 0
                    assert (t//p - t*pow(p,-1,r))%d == 0
                    old += 1
    print('Order cases, full / removed with exact order / removed with lower order:',full,dropped,old)


@cache
def trace_coeff(r):
    f = Poly(cyclotomic_poly(r,Z), Z)
    d = f.degree()//2
    return [int(f.nth(i+d)) for i in range(d+1)]


def factor(r,t,A,Q):
    # Paired roots evaluated by z^j + z^-j, z = gamma^t.
    def trace(j,x):
        a,b = 2,x
        for _ in range(j):
            a,b = b,x*b-a
        return a
    x = trace(t,Fraction(A-2*Q,Q))
    f = trace_coeff(r)
    B = f[0]+sum(c*trace(i,x) for i,c in enumerate(f[1:],1))
    out = B*Q**(t*(len(f)-1))
    assert out.denominator == 1
    return int(out)


def lehmer(A,Q,N):
    U = [0,1]
    for i in range(2,N+1):
        U.append((A if i%2 else 1)*U[-1]-Q*U[-2])
    return U


def check():
    count = paired = primes = old = 0
    N = 90
    params = [(1,-1),(4,-1),(9,1),(1,2),(1,8),(25,7),(4,5),(49,-8),
              (2,3),(-2,3),(7,2),(-7,-3),(5,-2),(19,4)]
    for A,Q in params:
        assert gcd(A,Q) == 1
        U = lehmer(A,Q,N)
        assert all(U[1:])
        cyclo = {}
        for n in range(3,N+1):
            f = Fraction(1)
            for d in divisors(n):
                f *= Fraction(U[d])**int(mobius(n//d))
            assert f.denominator == 1
            cyclo[n] = int(f)
            for r in divisors(n):
                if r <= 2:
                    continue
                t = n//r
                B = factor(r,t,A,Q)
                assert B == prod(cyclo[d] for d in divisors(n) if d//gcd(d,t) == r)
                paired += 1
                if prod(factorint(n)) == prod(factorint(r)):
                    assert B == cyclo[n]
                    count += 1
            for l in factorint(n):
                if (2*A*Q*(A-4*Q))%l == 0 or cyclo[n]%l:
                    continue
                assert cyclo[n]%(l*l) != 0
                m = n
                while m%l == 0:
                    m //= l
                assert U[m]%l == 0 and all(u%l for u in U[1:m])
                old += 1
            if n <= 35:
                for l,v in factorint(abs(cyclo[n])).items():
                    if (2*n*Q)%l:
                        assert (A*(A-4*Q))%l
                        assert all(u%l for u in U[1:n])
                        assert U[n]%l**v == 0 and U[n]%l**(v+1)
                        primes += 1
        if (A,Q) in [(1,8),(4,-1)]:
            assert all(v%2 == 0 for l,v in factorint(abs(cyclo[30])).items() if 30%l)
            print('Index 30 control, A, Q, cyclotomic value:',A,Q,cyclo[30])
    print('Old prime valuations:',old)
    assert old
    print('Trace products, equal-support identities, primitive valuations:',paired,count,primes)


def normalize():
    # Compare in the polynomial ring, including the sign convention at r=1.
    # For degree <= 100 the coefficient bounds needed here fit easily in ZZ.
    checks = 0
    for n in range(3,101):
        R = prod(factorint(n))
        w = n//R
        target = Poly(cyclotomic_poly(n,Z),Z)
        assert Poly(cyclotomic_poly(R,Z**w),Z) == target
        for p in factorint(n):
            r = R//p
            f = Poly((1 if r>1 else -1)*cyclotomic_poly(r,Z),Z)
            assert f.nth(0) == 1 and f.nth(1) == -mobius(r)
            assert f.compose(Poly(Z**(p*w),Z)) == target*f.compose(Poly(Z**w,Z))
            checks += 1
    print('Removed prime polynomial identities:',checks)


if __name__ == '__main__':
    normalize()
    order_check()
    check()
