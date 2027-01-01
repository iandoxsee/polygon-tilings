"""Exact checks for q15-odd.md. Run with Python 3.10+ without -O."""
from math import prod,gcd
from itertools import product
from fractions import Fraction
from functools import cache

def check(mprimes):
    primes=mprimes+(5,3)
    k=prod(primes)
    m=k//15
    vs=[(prod(v),(-1)**v.count(1)) for v in product(*[(1,p) for p in primes])]
    def crt(u):
        return sum(t*(k//p)*pow(k//p,-1,p) for t,p in zip(u,primes))%k
    def act(x,a,b,c,d):
        def mob(t,p):
            v,w=(t,1) if t<p else (1,0)
            top=a*v+b*w
            bot=(c*v+d*w)%p
            return top*pow(bot,-1,p)%p if bot else p
        return tuple(mob(t,p) for t,p in zip(x,mprimes))
    @cache
    def centered(x,z,w):
        xx=x+(z,w)
        u=crt([t if t<p else 1 for t,p in zip(xx,primes)])
        v=crt([int(t<p) for t,p in zip(xx,primes)])
        y=Fraction(0)
        for n,mu in vs:
            num=-sum((2*a-n)*(2*b-2*n*(2*b>n))
                     for j in range(n) if (a:=u*j%n) for b in [v*j%n])
            y+=mu*Fraction(num,8*n)
        assert y.denominator%2
        return y.numerator%2
    def f(x):return centered(x,0,0)
    def h(x):return centered(x,0,1)
    def g(x):return centered(x,1,0)
    def c(x):return centered(x,2,0)
    def A(x):return centered(x,1,1)
    def B(x):return centered(x,2,1)
    for x in product(*(range(p+1) for p in mprimes)):
        def y(a,b=0,c=0,d=1):return act(x,a,b,c,d)
        # General versions before the support hypothesis.
        assert h(x)^h(y(-1))==f(x)^f(y(3))
        assert A(x)==f(y(-1,1))^f(y(-2,2))^f(y(2,-2,1,0))
        assert g(x)==h(y(-1,1))^h(y(2,-2))^f(y(5,0,1,-1))
        assert g(x)^c(y(2))==h(y(-1,1))^f(y(3,-3,1,0))
        assert g(x)^g(y(-1))^c(x)^c(y(-1))==f(x)^f(y(5))
        assert B(x)==c(x)^g(y(3))^A(y(0,2,1,0))
        assert B(x)^B(y(-1,-1))==A(y(-2))^A(y(-1,-1,1,0))
        assert not sum(centered(x,a,0) for a in range(6))%2
        assert not sum(centered(x,2,b) for b in range(4))%2
    for i,p in enumerate(mprimes):
        for z in (0,1,2):
            for w in (0,1):
                for rest in product(*(range(q+1) for j,q in enumerate(mprimes) if j!=i)):
                    assert not sum(centered(rest[:i]+(a,)+rest[i:],z,w)
                                   for a in range(p+1))%2
    cls={}
    for b in range(m):
        x=tuple(15*b%p for p in mprimes)
        v=f(x)^ (sum(2*t*b*j//m for j in range(m//4+1,m//2+1) if gcd(j,m)==1
                    for t in (1,3,5,15))%2)
        assert cls.setdefault(gcd(b,m),v)==v
    print("Level",m,"centered identities and projection passed",flush=True)

def factor():
    # Sparse binary polynomials as sets of exponents
    def mul(x,y):
        a=set()
        for i in x:
            for j in y:a^={i+j}
        return a
    def d(i):return {i,-i}
    def a(i):return {0,i,-i}
    R=mul(a(2),a(10))^mul(mul(a(5),a(6)),d(1))
    assert R=={0,1,-1,4,-4,5,-5,6,-6,7,-7,8,-8}
    phi3={0,1,2}
    phi7=set(range(7))
    phi15={8,7,5,4,3,1,0}
    assert mul(R,{8})==mul(phi3,mul(phi7,phi15))
    print("Cyclotomic factorization checked")
if __name__=='__main__':
    assert __debug__
    factor()
    for P in ((7,),(11,),(13,),(17,),(7,11)):
        check(P)
    from peel_more import peel
    assert peel(1000,{3,5})==set()
