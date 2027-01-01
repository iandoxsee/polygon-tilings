"""Independent finite audits for q3.md, Python 3.10+ with assertions."""
from math import gcd, isqrt
from functools import cache
from fractions import Fraction as Q
from itertools import product

def factors(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            yield p
            while n%p==0:n//=p
    if n>1:yield n

def check_level(m):
    K=3*m
    primes=list(factors(m))
    assert all(m%(p*p) for p in primes)
    divs=[(v,(-1)**len(list(factors(K//v)))) for v in range(1,K+1) if K%v==0]
    def crt(xs):
        return sum((K//p)*pow(K//p,-1,p)*x for x,p in zip(xs,primes+[3]))%K
    @cache
    def f(x):
        c=crt([a if a<p else 1 for a,p in zip(x,primes)]+[0])
        e=crt([int(a<p) for a,p in zip(x,primes)]+[1])
        def part(v):
            return Q(-sum((2*a-v)*(2*b-2*v*(2*b>v))
                         for i in range(v) if (a:=c*i%v)
                         for b in [e*i%v]),8*v)
        s=sum(mu*part(v) for v,mu in divs)
        assert s.denominator%2
        return s.numerator%2
    def act(x,a,b,c,d):
        def image(t,p):
            u,v=(t,1) if t<p else (1,0)
            bot=(c*u+d*v)%p
            return (a*u+b*v)*pow(bot,-1,p)%p if bot else p
        return tuple(image(t,p) for t,p in zip(x,primes))
    def d(x):return f(x)^f(act(x,2,0,0,1))
    def R(x):return act(x,2,-3,1,-1)
    for x in product(*(range(p+1) for p in primes)):
        assert R(R(R(x)))==x
        assert f(x)^f(R(x))==d(act(x,1,0,1,-1))^d(x)^d(act(x,-2,3,0,1))
        scale=1
        for a,p in zip(x,primes):
            if a==p:scale*=p
        y=tuple((a*scale)%p for a,p in zip(x,primes))
        assert d(x)==d(y)
    def floor(a):
        return sum(2*a*j//m for j in range(m//4+1,m//2+1) if gcd(j,m)==1)%2
    vals={}
    for b in range(m):
        x=tuple(3*b%p for p in primes)
        bit=f(x)^floor(b)^floor(3*b)
        assert vals.setdefault(gcd(b,m),bit)==bit

def detected(m):
    js=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    @cache
    def w(a):
        return sum(t*a*j//m for j in js for t in (1,2,3,6))%2
    words={}
    for a in range(1,m):
        if words.setdefault(gcd(a,m),w(a))!=w(a):return True
    return False

def lucas(P,N):
    U=[0,1]
    for j in range(2,N+1):
        U.append(P*U[-1]-3*U[-2])
        if j<13:continue
        old=P*P-12
        for q in factors(j):old*=U[j//q]
        rem=U[j]
        while (g:=gcd(rem,old))>1:rem//=g
        assert isqrt(rem)**2!=rem,(P,j)

if __name__=='__main__':
    assert __debug__
    levels=[m for m in range(5,200,2) if m%3 and all(m%(p*p) for p in factors(m))]+[385,455,1001]
    for m in levels:check_level(m)
    print('Exact projective identities and projection at',len(levels),'levels including',levels[-3:])
    misses=[m for m in range(5,3001,2) if m%3 and not detected(m)]
    assert misses==[5]
    print('All odd levels 5..3000 prime to 3, misses',misses)
    ps=[p for p in range(4,201,2) if p%3]
    for p in ps:lucas(p,256)
    print('Direct witnesses at',len(ps)*244,'indices/coefficient pairs')
