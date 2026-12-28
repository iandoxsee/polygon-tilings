from math import gcd,prod
from sympy import primerange,mobius,divisors,totient
from sympy.external.ntheory import jacobi
from collections import Counter
from functools import cache
from mpmath import mp
mp.dps=100
stats=Counter()

def floor_sum(n,m,a,b=0):
    # sum over 0..n-1 of floor((ai+b)/m)
    z=0
    while True:
        A,a=divmod(a,m);B,b=divmod(b,m)
        z+=A*n*(n-1)//2+B*n
        n,b=divmod(n*a+b,m)
        if not n:return z
        a,m=m,a

for n in range(22):
 for m in range(1,34):
  for a in range(41):
   assert floor_sum(n,m,a)==sum(a*j//m for j in range(n))

@cache
def repunit(D,h):
    u=v=1
    for t in divisors(D):
        w=mobius(D//t)
        if w==1:u*=2**(h*t)-1
        elif w==-1:v*=2**(h*t)-1
    q,b=divmod(u,v)
    assert not b
    return q

@cache
def sign(D,r,c):
    s=repunit(D,1)
    # Phi_D has constant term +1 if D>1 and -1 otherwise
    pm=1 if D>1 else -1
    sigma=1 if (pm*s)%4==1 else -1
    return sigma*jacobi(repunit(D,c)*s,(1<<r)-1)

@cache
def actual(D,r,p):
    den=repunit(D,p)//repunit(D,1)
    return jacobi((1<<r)-1,den)

@cache
def sign2(D,r,c):
    # independent reduction of the two symbols, before multiplication
    a,b=repunit(D,1),repunit(D,c)
    sig=1 if ((1 if D>1 else -1)*a)%4==1 else -1
    t=r%(D*c)
    return sig*jacobi((1<<t)-1,a)*jacobi((1<<t)-1,b)*(-1)**((a+b-2)//2)

for D in (1,3,7,9,15,21,27,35,45,63,105,225):
    T=[int(d) for d in divisors(D) if mobius(D//d)]
    for P,Q,a in ((1,2,0),(1,2,1),(3,5,0),(-3,7,0),(3,5,1),(4,5,0),(-4,7,1),(3,10,3)):
        if not a:b,v=P*P-2*Q,-Q
        else:
            b,w=P,Q
            for _ in range(a):
                b,w,v=b*b-2*w,w*w,w
        ref=[]
        rho=int(Q%2==0 and v%4==2)
        if Q%2:
            if P%2:ref=[6,2] if v%4==1 else [3]
            elif v%4==3:ref=[2]
        if v>0:ref.append(2)
        eta=mp.acos(mp.mpf(-b)/(2*v))/(2*mp.pi)
        @cache
        def cut(h):
            t=eta*h
            assert abs(t-mp.nint(t))>mp.mpf('1e-80')
            return int(t)
        @cache
        def L(h):return [cut(h)]+[h//x for x in ref]
        def Z(c):return sum(cut(t*c) for t in T)%2
        pools=[[],[]]
        for c in range(1,2000,12):
            if len(pools[Z(c)])<6:pools[Z(c)].append(c)
            if min(map(len,pools))>=6:break
        assert min(map(len,pools))==6
        pairs=list(zip(*pools))
        start=max(D,max(pools[0]),max(pools[1]))
        for r in [x for x in primerange(start+1,start+1400) if x%12==1][:18]:
            def at(c):
                J=sign(D,r,c) if rho else 1
                assert J in (1,-1)
                return (sum(floor_sum(d+1,r,t*c) for t in T for d in L(r))+int(J<0))%2
            def fixed(c):
                s=0
                for t in T:
                    n=t*c
                    s+=sum(floor_sum(d+1,n,r%(2*n)) for d in L(n))
                if rho:
                    assert sign(D,r,c)==sign2(D,r,c)
                    s+=int(sign2(D,r,c)<0)
                    stats['reciprocal signs']+=1
                return s%2
            scores={c:at(c) for c in sum(pools,[])}
            dist=0
            for c,d in pairs:
                pred=(cut(r)+fixed(c)+fixed(d))%2
                assert pred==scores[c]^scores[d]
                stats['comparisons']+=1
                dist+=pred
                if gcd(c*d,D)>1:stats['noncoprime probes']+=1
            for bit in (0,1):
                assert sum(g!=bit for g in scores.values())>=dist
                stats['omitted residue bounds']+=1
            if rho and D<64:
                for p in list(primerange(D+3,D+35))[:3]:
                    if p!=r:
                        assert actual(D,r,p)==sign(D,r,p%r)
                        stats['direct checks']+=1
            stats['test rows']+=1
    print(D,stats,flush=True)
