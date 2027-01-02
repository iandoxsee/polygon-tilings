"""Audit real-parameter normalization including nonsquare positive numerators."""
from math import gcd, acos, pi, sqrt, prod, isqrt
from sympy import divisors, mobius
from geometry31 import W
from runpy import run_path
from pathlib import Path
signs=run_path(str(Path(__file__).with_name('audit-geo31.py')))['signs']

def test(n):
    labels=[a for a in range(1,(n+1)//2) if gcd(a,n)==1]
    rr=[1+24*i for i in range(n//gcd(n,12)) if gcd(1+24*i,n)==1]
    w=W(n)
    dy=signs((-5*pow(2,-1,w))%w,w,rr)
    top=[d for d in divisors(n) if mobius(n//d)==1]
    bot=[d for d in divisors(n) if mobius(n//d)==-1]
    for v in range(1,13):
        for u in range(1,4*v):
            if gcd(u,v)!=1 or u%v==0:
                continue
            x=acos(sqrt(u/v)/2)/pi
            assert min(abs(x-a/n) for a in labels)>1e-11
            L=[0,1]
            for j in range(2,n+1):
                L.append((u if j%2 else 1)*L[-1]-v*L[-2])
            A,rem=divmod(prod(abs(L[d]) for d in top),prod(abs(L[d]) for d in bot))
            assert not rem and A
            m=A//gcd(2,A)
            assert m%2
            real=signs((u*pow(v,-1,m)-2)%m,m,rr)
            def negative(a):
                if u%4==0:
                    return v%4==1
                if u%4==2:
                    return (v%4==1)==(4*a<n)
                z=(u*v)%4
                ref=(z==1 and 3*a<n) or (z==3 and 6*a>n)
                return ref!=(u%4==3)
            for i,r in enumerate(rr):
                parity=sum(a*r//n for a in labels if (a/n<x)!=negative(a))
                assert (-1)**parity==real[i]*(dy[i] if v%4==2 else 1),(n,u,v,r)
                yield u
if __name__=='__main__':
    from collections import Counter
    counts=Counter(u for n in range(31,71) for u in test(n))
    print(sum(counts.values()),'Lehmer sign checks,',
          sum(c for u,c in counts.items() if isqrt(u)**2!=u),'nonsquare,',
          sum(c for u,c in counts.items() if u%4==2),'twice odd')

