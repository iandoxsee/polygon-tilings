"""Exact rational budgets for arch40.md. No assumption of spectral truth in the code."""
from fractions import Fraction as F
from functools import cache
from math import prod
from itertools import combinations
from audit39 import ln
import sys

@cache
def upper(x):
    a=ln(x)[1]*100
    return F(a.numerator//a.denominator+1,100)

def subsets(S):
    for j in range(len(S)+1):
        yield from combinations(S,j)

K={1:110,3:143,5:159,15:192}
@cache
def branch(m,d,h):
    # Worst-case cost divided by h, including one discarded branch for d > 1.
    def part(e):
        u=max(1,e-1)
        return F(3239*u,10000*e), u*((K[e]+F('20.3')*upper(m))/h+F('10.15'))+(e>1)/h
    c,t=part(d)
    if d>1 and m%3==0:
        c1,t1=part(1)
        c,t=(c+c1)/2,(t+t1)/2
    return c,t

def table(N,U,B):
    ps=[p for p in range(2,128) if all(p%j for j in range(2,p))]
    head=[p for p in ps if p<=B]
    tail=[p for p in ps if p>B]
    assert prod(tail)>U
    worst=1
    count=0
    for small in subsets(head):
        m0=prod(small)
        for j in range(len(tail)):
            lower=max(N,m0*prod(tail[:j]))
            if lower>U:break
            w=len(small)+j
            if w==0:continue
            W=2**(w-1)
            L=upper(lower)
            density=prod((F(p-1,p) for p in (*small,*tail[:j])),start=F(1))
            for h in (F(1,3),F(5,3),F(4)):
                # Real case, or nonreal with exact certificates, or Voutier.
                E=F(150) if U<=10**8 and h<4 else (1 if h>=4 else 12)*F(179)*(L/2+F('1.18'))**2
                cost=E+3*(W*L+L+5)
                best=-100
                for cut in subsets(small):
                    m=prod(cut)
                    if m0%5==0 and m%5:continue
                    phi=prod(p-1 for p in cut)
                    factor=F(m,phi)
                    for d in ((1,) if m%5==0 or h<1 else (3,5,15)):
                        if lower<30*d*m:continue
                        gain,fees=branch(m,d,h)
                        slack=density*factor-1+gain-(fees*m+cost*factor)/lower
                        if slack>best:
                            best=slack
                            data=m0,j,h,lower,m,d
                count+=1
                if best<worst:
                    worst=best
                    key=data
    print(N,U,'rows',count,'surplus >',int(worst*10**6),'/10^6; limiting row',key)
    assert worst>F(11,1000)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use default assertions')
    table(1500000,10**8,13)
    table(10**8,10**16,17)
    if '--angles' in sys.argv:
        import angle33
        angle33.N=10**8
        angle33.verify()
