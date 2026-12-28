"""Exact Fisher information for a contrast between the two halves of a strip."""
from collections import defaultdict
from fractions import Fraction as F
from math import sqrt
from boundary import modes


def contrast(k, half, x=1):
    # Even total length. Evaluate unnormalized first/second moments at
    # zero contrast. For x=1 these stay integers.
    assert x == 1 or isinstance(x, F)
    z,a,b = 1,0,0
    from functools import lru_cache
    @lru_cache(None)
    def moves(used):
        if used==(1<<k)-1:
            return [(0,0)]
        bit=(used+1)&~used
        out=[(m|bit,d) for m,d in moves(used|bit)]
        if 2*bit<1<<k and not used & (2*bit):
            out.extend((m,d+1) for m,d in moves(used|bit|2*bit))
        return out
    states={0:(z,a,b)}
    for i in range(2*half):
        new=defaultdict(lambda:[0,0,0])
        for mask,(z,a,b) in states.items():
            for m,v in moves(mask):
                w=x**v
                t=v if i<half else -v
                s=new[m]
                s[0]+=w*z
                s[1]+=w*(a+t*z)
                s[2]+=w*(b+2*t*a+t*t*z)
        states=new
    z,a,b=states[0]
    assert a==0
    return F(b,z)


def test(k,l):
    # Rebuild all actual flip increments from bit masks.
    from quantum import tilings
    states=tilings(k,l)
    by_count=defaultdict(list)
    flips=set()
    for h,v in states:
        left=sum(1<<i for i in range(k*l) if 2*(i%l)<l-1)
        right=sum(1<<i for i in range(k*l) if 2*(i%l)>l-1)
        by_count[v.bit_count()].append((v&left).bit_count()-(v&right).bit_count())
        both=h & (h>>l)
        while both:
            a=both & -both
            both-=a
            if v.bit_count()==(l-2 if l%2==0 else (l-2)*k//2):
                assert (h^a^(a<<l),v|a|(a<<1)) in states
                flips.add(a)
    assert len(flips)==(k-1)*(l-1)
    assert all(sum(row)==0 for row in by_count.values())
    if l%2==0:
        for x in [F(1),F(3,2)]:
            q=sum(x**v*sum(d*d for d in row) for v,row in by_count.items())
            z=sum(x**v*len(row) for v,row in by_count.items())
            assert q/z==contrast(k,l//2,x)


if __name__=='__main__':
    assert __debug__
    for k in range(2,7):
        for l in range(2,8):
            if k*l%2==0:
                test(k,l)
    print("All common flip levels, conditional means and transfer comparisons passed.")
    print("width length  contrast information / length   long-strip limit")
    for k in (2,4,5,8):
        target=sum(a/(1+a*a)**1.5 for a in modes(k,False))
        for n in (2,10,50,200):
            info=contrast(k,n)
            print(f"{k:4d} {2*n:5d} {float(info/(2*n)):24.8f} {target:18.8f}")
