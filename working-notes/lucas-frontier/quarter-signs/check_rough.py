"""Independent finite tests for rough-order.md, Python 3.10+."""
from math import gcd
from check_common_order import rank, prime_list, floor_check
from check_transfer import primes
from check_five_ratios import passes


def order(a,p):
    v = p-1
    for q in primes(v):
        while v % q == 0 and pow(a, v//q, p) == 1:
            v //= q
    return v


def bulk(limit):
    # Illustrative finite cutoff: discard 2 and 3, then use either the
    # entire remaining order or a single prime divisor of it.
    ps = prime_list(limit)
    count = multi = beyond = new_bound = 0
    for p in ps[3:]:
        r = p-1
        while gcd(r,6)>1:
            r //= gcd(r,6)
        if r**3 <= p*p:
            continue
        h = (p-1)//r
        assert rank(p,h)==5*h-6, (p,r)
        count+=1
        if len(primes(r))>1:
            multi+=1
            if max(primes(r))**3 <= p*p:
                beyond+=1
                if p>=10000*h**3:
                    new_bound+=1
    print('p <=',limit,'candidate ranks',count,'multiple distinct factors',multi,
          'outside single-prime size range',beyond,'also pass explicit bound',new_bound)


def small():
    ps=prime_list(800)
    examples=[]
    tests=0
    for p in ps[3:]:
        for r in range(15,p,2):
            if (p-1)%r or len(primes(r))<2:
                continue
            h=(p-1)//r
            if h**3>p or not passes(p,h):
                continue
            assert rank(p,h)==5*h-6
            good=[s for s in ps if s<p and all(pow(s,(p-1)//l**(valuation(p-1,l)-valuation(r,l)+1),p)!=1 for l in primes(r))]
            assert good == [s for s in ps if s<p and order(s,p)%r==0]
            # At least one prime for which using just the largest factor
            # does not pass the earlier exact five-block test.
            if not passes(p,(p-1)//max(primes(r))):
                examples.append((p,r,h))
            S = tuple(s for s in good if s>2)
            for t in ((2,4,8) if 2 in good and r%3 else (2,)):
                assert floor_check(p,t,S*2), (p,r,t)
                tests+=1
    print('Repeated lists, direct floors',tests)
    print('Single largest factor fails old rank, composite passes',len(examples),examples[:6])


def valuation(n,q):
    k=0
    while n%q==0:
        k+=1
        n//=q
    return k


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    assert primes(196831)==(196831,) and primes(98415)==(3,5)
    assert [order(s,196831) for s in (3,5,7)]==[196830,98415,98415]
    assert not passes(151,50) and not passes(151,30) and passes(151,2)
    assert all(order(s,151)%75==0 for s in (5,7,11,13,17))
    small()
    bulk(10000)
