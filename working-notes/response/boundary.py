"""Free and cylindrical dimers. Compare exact histograms with the mode product."""
from collections import defaultdict
from functools import lru_cache
from math import pi, cos, sin, exp, sqrt


def modes(k, wrap):
    if not wrap:
        return [cos(pi*j/(k+1)) for j in range(1,k//2+1)]
    assert k >= 3
    if k % 2:
        return [sin(pi*j/k) for j in range(1,(k+1)//2)]
    return [sin(pi*(2*j+1)/k) for j in range(k//2)]


def counts(k,l,wrap):
    @lru_cache(None)
    def moves(used):
        if used == (1<<k)-1:
            return [(0,0)]
        a = (used+1) & ~used
        out = [(m|a,v) for m,v in moves(used|a)]
        if 2*a < 1<<k and not used & (2*a):
            out.extend((m,v+1) for m,v in moves(used|a|2*a))
        if wrap and a==1 and not used & (1<<(k-1)):
            out.extend((m,v+1) for m,v in moves(used|a|(1<<(k-1))))
        return out

    states = {(0,0):1}
    for _ in range(l):
        nxt = defaultdict(int)
        for (mask,v),count in states.items():
            for m,d in moves(mask):
                nxt[m,v+d] += count
        states = nxt
    return {v:z for (m,v),z in states.items() if m==0}


def product(k,l,wrap):
    if k*l%2:
        return [0]
    res = [1]
    for a in modes(k,wrap):
        prev,cur = [0],[1]
        for _ in range(l):
            prev,cur = cur,[u+2*a*v for u,v in zip(prev+[0,0],[0]+cur)]
        new = [0]*(len(res)+len(cur)-1)
        for i,u in enumerate(res):
            for j,v in enumerate(cur):
                new[i+j] += u*v
        res = new
    return res


def stationary(k,wrap):
    vals = modes(k,wrap)
    def der(h):
        return sum(y*(1-2*y*y)/(1+y*y)**2.5 for y in (exp(h)*a for a in vals))
    lo,hi = -1,1
    assert der(lo)>0>der(hi)
    for _ in range(60):
        mid=(hi+lo)/2
        if der(mid)>0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


if __name__ == '__main__':
    assert __debug__
    checks = 0
    for k in range(3,10):
        for l in range(1,9):
            for wrap in (False,True):
                d = counts(k,l,wrap)
                p = product(k,l,wrap)
                assert max(d,default=0)<len(p)
                for i,a in enumerate(p):
                    assert abs(a-d.get(i,0)) < 1e-10*max(d.get(i,0),1)
                checks += 1
    print(checks,'histograms agree, every coefficient, relative tolerance 1e-10')
    print('width   free x     cylinder x   k^2 h_cyl   limit')
    for k in (6,7,12,13,30,31,80,81,200,201,600,601):
        hc = stationary(k,True)
        c = (-1 if k%2 else 2)*pi**2/6
        print(f'{k:5} {exp(stationary(k,False)):11.8f} {exp(hc):11.8f} {k*k*hc:11.7f} {c:11.7f}')

    def rectangle(k,l):
        assert k*l%2==0
        ratios=[a/b for a in modes(k,False) for b in modes(l,False)]
        # Each contribution is 4p(1-p), p=y^2/(1+y^2).
        def der(h):
            x=exp(h)
            return sum(y*(1-y)/(1+y)**3 for y in ((x*r)**2 for r in ratios))
        lo,hi=-0.5,0.5
        assert der(lo)>0>der(hi)
        for _ in range(48):
            mid=(lo+hi)/2
            if der(mid)>0:
                lo=mid
            else:
                hi=mid
        return (lo+hi)/2
    print("k by 2k   k*h        prediction")
    for k in (10,20,50,100,200):
        h=rectangle(k,2*k)
        print(f'{k:4} {k*h:13.7f} {pi/(8*sqrt(2)):14.7f}')
