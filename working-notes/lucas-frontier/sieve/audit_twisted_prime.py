"""Exact checks for twisted-prime.md. Requires Python 3 and SymPy."""
from math import comb
from fractions import Fraction
from sympy import cyclotomic_poly, factorint, Poly, symbols
from functools import lru_cache
X = symbols('X')


@lru_cache(None)
def factor(k):
    return Poly(cyclotomic_poly(k, X), X)


def eval_hom(k, a, b):
    coeff = list(map(int, factor(k).all_coeffs()))
    value = 0
    for j,c in enumerate(coeff):
        value = value*a + c*b**j
    return value


def norm_check(p, h, t, a, b):
    # t contains extra copies of primes dividing hp. h includes the 2 if present.
    z = Poly(sum(a**(t*(p-1-i))*b**(t*i)*X**i for i in range(p)), X)
    n = p*h*t
    norm = int(factor(h).resultant(z))
    assert norm == eval_hom(n, a, b)
    if b % 2 == 0 and t >= 2:
        assert norm % 4 == 1


def pade(a,b):
    # Clear by 4^a * binom(a+b,b), not the factorial of the parameters.
    B = []
    t = Fraction(1)
    for i in range(b+1):
        if i:
            t *= Fraction(2*a+3-2*i,2*i)
        B.append((-1)**i*comb(a+b-i,a)*t)
        assert abs(B[-1]) <= comb(a+b,b)*comb(b,i)
        assert (B[-1]*4**i).denominator == 1
    C = [Fraction(comb(2*i,i),4**i) for i in range(a+b+2)]
    v = [sum(B[j]*C[i-j] for j in range(min(i,b)+1)) for i in range(len(C))]
    assert all((x*4**a).denominator == 1 for x in B+v[:a+1])
    assert not any(v[a+1:-1]) and v[-1]


if __name__=='__main__':
    ncases=0
    for h in (1,2,3,5,6,10,15,30):
        for p in [3,5,7,11,17]:
            if h%p==0:
                continue
            for t in sorted({1,p,min(factorint(h*p))}):
                for a,b in [(4,5),(3,4),(-3,5),(3,-2),(2,3)]:
                    norm_check(p,h,t,a,b)
                    ncases+=1
    print(ncases, 'homogeneous products via integer resultants')
    n=0
    for a in range(1,29):
        for b in range(a+1):
            pade(a,b)
            n+=1
    print(n, 'Padé orders and denominators')
    for d,u,v,x in [(17,4,1,5),(41,32,5,7)]:
        assert u*u-d*v*v==-1 and x*x-d==8 and d%3==2
    print('quadratic norms and inertness at 3 checked')
