"""Recurrence-only checks for squarefree screens. Python 3.10+."""
from collections import Counter
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def primes(n):
    return [p for p in range(2,n+1) if all(p%i for i in range(2,isqrt(p)+1))]


def lucas(P,Q,cap):
    u=[0,1]
    for _ in range(cap-1):
        u.append(P*u[-1]-Q*u[-2])
    return u


def witness(u,delta,n):
    # Remove primes of the discriminant and ALL earlier terms,
    # deliberately avoiding rank and cyclotomic identities.
    a=abs(u[n])
    assert a
    for old in [delta]+u[1:n]:
        while (c:=gcd(a,old))>1:
            a//=c
    return isqrt(a)**2!=a


def check():
    cap=310
    ps=primes(cap)
    ix={}
    for n in range(13,cap+1):
        factors=[p for p in ps if n%p==0]
        if prod(factors)!=n: continue
        ix[n]=factors
    count=Counter()
    for P in range(-6,7):
        for Q in range(-12,13):
            if not P*Q or gcd(P,Q)>1 or P*P in (Q,2*Q,3*Q,4*Q): continue
            count['pairs']+=1
            delta=P*P-4*Q
            u=lucas(P,Q,cap)
            for n,factors in ix.items():
                returns=[]
                for r in factors:
                    rank=next((j for j in range(1,n+1) if u[j]%r==0),None)
                    if n == r and delta%r == 0:
                        assert u[n]%(r*r) and u[n]%r==0
                        count['ramified']+=1
                        returns.append(r)
                    if rank==n//r:
                        assert r>=5 and ((r-1)%rank==0 or (r+1)%rank==0)
                        assert delta%r
                        assert u[n]%u[rank]==0
                        assert (u[n]//u[rank])%(r*r) and (u[n]//u[rank])%r==0
                        returns.append(r)
                assert len(returns)<=1
                t=returns[0] if returns else 1
                if returns: count['exact returns']+=1
                multi = sum(p>2 for p in factors)>=2
                ok=witness(u,delta,n)
                for p in factors:
                    if p<5: continue
                    y=1
                    for j in range(1,n//p+1):
                        if (n//p)%j==0:
                            assert u[p*j]%u[j]==0
                            y*=u[p*j]//u[j]
                    count['cleaned products']+=1
                    assert gcd(y,24)==1
                    if multi:
                        assert y%3==1
                    signed = t if t*y%3==1 else -t
                    if Q%2==0:
                        assert (y-(1+Q if n%2==0 else 1-Q))%8==0
                    if y<0: count['negative products']+=1
                    assert ok == (signed*y<0 or isqrt(signed*y)**2!=signed*y)
                if not ok:
                    count['actual failures']+=1
                    if n==30: print('Boundary failure',P,Q,n,t)
                    assert n<=30
                count['squarefree comparisons']+=1
    for P in range(-9,10,2):
        for Q in range(-19,21):
            if Q%8 not in (5,7) or gcd(P,Q)!=1: continue
            for p in primes(74):
                if p%12 not in (5,7):continue
                t=p
                while 6*t<=500:
                    u=lucas(P,Q,6*t)
                    for n in [3*t,6*t]:
                        assert witness(u,P*P-4*Q,n)
                        count['tower checks']+=1
                    t*=p
    for k,v in count.items(): print(k,v)
    # A genuine twisted failure and an example where mod 24 alone cannot decide.
    u=lucas(1,2,30)
    y=prod(u[5*j]//u[j] for j in [1,2,3,6])
    assert -5*y==4895**2 and not witness(u,-7,30)
    u=lucas(1,5,1001)
    y=prod(u[13*j]//u[j] for j in [1,7,11,77])
    assert y>0 and y%24==1 and isqrt(y)**2!=y and witness(u,-19,1001)
    print("Boundary control and modulus-24 limitation confirmed")
    print("All checks passed")


if __name__=="__main__":
    check()
