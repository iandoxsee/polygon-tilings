"""Exact checks of the finite auxiliary-prime argument, Python 3.10+."""
from fractions import Fraction as Q
from math import gcd, prod
from functools import cache
from itertools import product
if not __debug__:
    raise RuntimeError("Enable assertions")

def r(n, i):
    return 2*(i % n)-n if i % n else 0

@cache
def twelve(a, n):
    # 12 times the classical Dedekind sum, by Euclidean recursion.
    a %= n
    if not a:
        assert n == 1
        return Q(0)
    return Q(a*a+n*n+1, a*n) - 3 - twelve(n, a)

def mob(ps):
    for bits in product((0,1), repeat=len(ps)):
        yield prod(p**i for p,i in zip(ps,bits)), (-1)**sum(bits)

def period(k, ps, n, c):
    def diff(d):
        return twelve(n,d)-twelve(n,2*d)
    return sum(mu*(k//z)*((k//z)*diff(c)-diff(c//(k//z))) for z,mu in mob(ps))

def check_level(l, ps, n):
    assert l % prod(ps) == 0 and gcd(l,n) == 1
    h = [(r(n,2*x)-r(n,x))//2 for x in range(n)]
    assert all(h[x] % 2 == ((2*x % n) ^ x) % 2 for x in range(n))
    @cache
    def corr(a):
        return sum(h[x]*h[a*x%n] for x in range(1,n//2+1))
    def check(k,c):
        j = sum(mu*(k//z)**2 for z,mu in mob(ps))
        assert j%64 == 0
        lhs = n*n*(period(k,ps,n,c) - period(k,ps,n,2*c))
        rhs = j*(n*c+24*corr(2*c%n)) - 24*sum(mu*(k//z)*corr(2*(c//k)*z%n) for z,mu in mob(ps))
        assert lhs == rhs, (k,n,c,lhs,rhs)
        return lhs
    count = hit = 0
    for u in range(1,n):
        if gcd(u,n)!=1:
            continue
        count += 1
        d = check(l,l*u)
        if l%9 == 0:
            d -= check(l//3,l*u)
        v = sum(corr(2*z*u%n) for z,_ in mob(ps+([3] if l%9==0 else [])))%2
        assert d%16 == 8*v
        hit += v
    return count, hit

def check_projection(p,e):
    n = p**e
    units = [x for x in range(1,n) if x%p]
    ker = [x for x in units if pow(x,p-1,n)==1]
    assert len(ker)==p-1
    h = lambda x: (x%n ^ (2*x)%n)&1
    low = [x for x in units if x*2<n]
    def fiber(x): return pow(x,p-1,n)
    def push(fn):
        out = set()
        for x in low:
            if fn(x):
                out ^= {fiber(x)}
        return out
    f = push(h)
    # Compare the projected correlation with F F*.
    paired = set()
    for x in f:
        for y in f:
            paired ^= {x*pow(y,-1,n)%n}
    corr = push(lambda z: sum(h(x)*h(z*x) for x in low)%2)
    assert corr == paired
    assert all((fiber(x) in f) == (sum(h(x*t) for t in ker if 2*t<n)%2) for x in units)
    return len(low)

if __name__ == "__main__":
    levels = [(105,[3,5,7]),(45,[3,5]),(315,[3,5,7]),(3645,[3,5]),
              (15015,[3,5,7,11,13]),(45045,[3,5,7,11,13])]
    print("level   endpoint pairs   nonzero parity differences")
    for l,ps in levels:
        data = [check_level(l,ps,n) for n in range(3,152,2) if gcd(n,l)==1]
        print(f"{l:5} {sum(x for x,y in data):16} {sum(y for x,y in data):29}")
    cases = [(3,4),(5,3),(7,3),(11,2),(13,2),(17,2),(19,2),(41,2)]
    print("Projected correlation checks",sum(check_projection(p,e) for p,e in cases))


    # Direct evaluation from the sawtooth definition, without reciprocity.
    def raw(c):
        return Q(3*sum(r(c,j)*r(c,13*j) for j in range(c)), c*c)
    def direct(k, ps, c):
        return sum(mu*v*(v*(raw(c)-raw(2*c))-raw(c//v)+raw(2*c//v))
                   for z,mu in mob(ps) for v in [k//z])
    print("Numerator 13, direct and recursive period evaluations")
    for l,ps,values in [(105,[3,5,7],[-133368,-191136]),(45,[3,5],[-15072,-648])]:
        for c,target in zip([l,2*l],values):
            for test in (direct,lambda k, ps, c: period(k,ps,13,c)):
                assert test(l,ps,c) - (test(15,ps,c) if l==45 else 0) == target
            print("L =",l,"C =",c,"period =",target,"mod 16 =",target%16)
