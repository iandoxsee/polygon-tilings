"""Five ratios for one missing multiplier. Run python3 check_five_ratios.py."""
from math import gcd,lcm,isqrt
from functools import cache
from fractions import Fraction as Q
from itertools import combinations

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(2,isqrt(p)+1))]

@cache
def order_square(c,p):
    g=c*c%p
    assert g
    k,a=1,g
    while a!=1:g=g*c*c%p;k,a=k+1,g
    return k

def index(c,p,others):
    t=order_square(c,p)
    return (p-1)//t*gcd(t,lcm(*(order_square(c,r) for r in others)))

def rem(t,base):
    while t and t.bit_length() in base:t^=base[t.bit_length()]
    return t

@cache
def passes(p,h):
    assert (p-1)%h==0 and h%2==0
    if p<7 or p-3<h-2:return False
    for g in range(2,p):
        logs={pow(g,i,p):i%h for i in range(p-1)}
        if len(logs)==p-1:break
    base={}
    parity={}
    for x in range(1,p-1):
        if (2*x+1)%p==0:continue
        a,b,c=logs[x],logs[(2*x+1)%p],logs[x+1]
        labels=a,b,a-b,c,b-c
        for d,basis in [(h,base),(2,parity)]:
            v=sum(1<<(i*d+k%d) for i,k in enumerate(labels))
            t=rem(v,basis)
            if t:basis[t.bit_length()]=t
    if any(rem(5<<i,base) for i in range(h-2)):return False
    return not rem(3|(3<<4),parity) and not rem(3|(3<<2)|(3<<6),parity)

def check_prime(p):
    def I(a):
        return sum((Q(1,2)-Q((a*i)%p,p))*i for i in range(1,p//2+1))
    def J(a):
        t=I(2*a)-I(a)
        assert t.denominator%2
        return t.numerator%2
    j={x:J(x) for x in range(1,p)}
    for x in range(1,p-1):
        if (2*x+1)%p==0:continue
        y=2*x+1
        z=x+1
        assert I(pow(x,-1,p))==-I(2*x)
        assert j[x]==j[pow(x,-1,p)]
        assert I(2*z)-I(z)==I(x)-I(x*pow(z,-1,p))
        assert j[x]^j[y%p]^j[x*pow(y,-1,p)%p]^j[z]^j[y*pow(z,-1,p)%p]==0

def check_composite(p,r):
    n=p*r
    def j(a,b):
        def I(v):
            z=0
            for k in range(v):
                t,w=a*k%v,b*k%v
                if t:z+=(2*t-v)*(w-v*(2*w>v))
            return Q(-z,4*v)
        t=I(n)-I(p)-I(r)
        assert t.denominator%2
        return t.numerator%2
    def J(a,b):return j(a,b)^j(2*a,b)
    for a,b in [(x,1) for x in range(n)]+[(1,y) for y in range(n) if gcd(y,n)>1]:
        assert not J(a,b)^J(2*a+b,b)^J(a,2*a+b)^J(a+b,b)^J(2*a+b,a+b)

if __name__=='__main__':
    assert __debug__
    for p in primes(97):check_prime(p)
    for p,r in [(3,5),(3,7),(5,7),(7,11)]:check_composite(p,r)
    print('Raw identities checked')
    print('h=2 failures', [p for p in primes(97) if not passes(p,2)])
    for c in [3,5,7,11,13,17,19,23,29,31,37]:
        ps=[p for p in primes(2000) if p!=c]
        hits=[p for p in ps if passes(p,index(c,p,()))]
        pairs=list(combinations([p for p in ps if p<=500],2))
        covered=sum(passes(p,index(c,p,[r])) or passes(r,index(c,r,[p])) for p,r in pairs)
        print(c,len(hits),len(ps),covered,len(pairs))
