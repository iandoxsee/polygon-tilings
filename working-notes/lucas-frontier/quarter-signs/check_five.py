"""Local rank test for the missing multiplier 5. Python 3.10+."""
from functools import cache
from math import gcd,isqrt,lcm
from check_transfer import test

def primes(n):
    return [p for p in range(7,n+1,2) if all(p%d for d in range(2,isqrt(p)+1))]
@cache
def order4(p):
    a,k=4%p,1
    while a!=1:
        a=a*4%p
        k+=1
    return k

def index(p,others):
    n=order4(p)
    return (p-1)//n*gcd(n,lcm(*(order4(q) for q in others)))

def reduce_bits(w,base):
    while w and w.bit_length() in base:w^=base[w.bit_length()]
    return w

@cache
def certificate(p,h):
    if p-5<h:return False
    # The h-th power subgroup has size (p-1)/h. Its cosets are
    # distinguished by raising to this size.
    ranks={}
    def label(a):
        k=pow(a,(p-1)//h,p)
        return ranks.setdefault(k,len(ranks))
    label(1)
    base={}
    cols=[label(i) for i in range(1,p)]
    assert len(ranks)==h
    for t in range(2,p):
        xinv=pow(t,-1,p)
        args=(2-t,2+xinv,2*(t-2)*pow(t-1,-1,p),3-xinv)
        if any(a%p==0 for a in args):continue
        row=sum(1<<(i*h+cols[a%p-1]) for i,a in enumerate(args))
        w=reduce_bits(row,base)
        if w:base[w.bit_length()]=w
        if len(base)==4*h-3:return True
    return all(not reduce_bits((1+(1<<j))<<h,base) for j in range(1,h))

if __name__=='__main__':
    assert __debug__
    ps=primes(10000)
    bad=[p for p in ps if not certificate(p,index(p,()))]
    print('Local certificate at prime levels:',len(ps)-len(bad),'of',len(ps),'failures',bad)
    pairs=[(p,q) for p in ps if p<=500 for q in [3]+ps if q<p]
    fail=[(p,q) for p,q in pairs if not certificate(p,index(p,[q])) and
        (q==3 or not certificate(q,index(q,[p])))]
    print('Semiprime supports:',len(pairs)-len(fail),'of',len(pairs),'first misses',fail[:10])
    assert all(test(p,(5,)) for p in bad)
    print('Remaining prime levels verified by floors')
    for p in [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]:
        for h in range(1,p):
            if (p-1)%h==0 and certificate(p,h):assert test(p,(5,))
