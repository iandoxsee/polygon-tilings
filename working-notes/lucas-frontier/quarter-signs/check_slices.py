"""Evaluate the projective functions for the 5 and 15 drafts from scratch."""
from fractions import Fraction
from functools import cache
from math import gcd,prod
from itertools import product

def check(ell, primes):
    ps=primes+[ell]
    K=prod(ps)
    ds=[(prod(d),(-1)**d.count(1)) for d in product(*[(1,p) for p in ps])]
    def crt(vals):
        return sum(v*(K//p)*pow(K//p,-1,p) for v,p in zip(vals,ps))%K
    def act(x,a,b,c,d):
        def mob(y,p):
            u,v=(y,1) if y<p else (1,0)
            t=(c*u+d*v)%p
            return (a*u+b*v)*pow(t,-1,p)%p if t else p
        return tuple(mob(t,p) for t,p in zip(x,primes))
    @cache
    def j(x,z):
        xx=x+(z,)
        c=crt([u if u<p else 1 for u,p in zip(xx,ps)])
        e=crt([int(u<p) for u,p in zip(xx,ps)])
        tot=0
        for v,mu in ds:
            num=0
            for t in range(1,v):
                a,b=c*t%v,e*t%v
                if a:num-=(2*a-v)*(2*b-2*v*(2*b>v))
            tot+=Fraction(mu*num,8*v)
        assert tot.denominator%2
        return tot.numerator%2
    def f(x):return j(x,0)
    def d(x):return f(x)^f(act(x,2,0,0,1))
    def A(x):return d(act(x,-1,1,0,1))^f(act(x,2,-2,1,0))
    for x in product(*(range(p+1) for p in primes)):
        assert f(act(x,0,2*ell,1,0))==f(x)
        if ell==5:
            assert A(x)==j(x,1)
            assert sum(A(act(x,*u)) for u in [(0,2,1,0),(-2,0,0,1),
                (1,-1,0,1),(2,0,-1,1)])%2==0
        else:
            assert d(act(x,0,3,1,0))==d(x)
            assert sum(d(act(x,a,b,c,e)) for a,b in [(1,0),(2,-3),(1,-3)]
                       for c,e in [(0,1),(1,-1),(1,-2)])%2==0
    return prod(p+1 for p in primes)
if __name__=='__main__':
    assert __debug__
    for ell in (3,5):
        levels=[[7],[11],[13],[7,11],[7,13],[11,13]]
        if ell==5:levels.extend([[3],[3,7],[3,11],[3,7,11]])
        print('Auxiliary prime',ell,'projective tuples checked',sum(check(ell,L) for L in levels))
