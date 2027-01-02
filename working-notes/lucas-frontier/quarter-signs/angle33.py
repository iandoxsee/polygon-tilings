"""Rational certification of the low-height angle gaps and midrange totients."""
from fractions import Fraction as F
from math import acos,pi,gcd,sqrt,factorial
from functools import lru_cache

N=2**20
S=10**44
def arctan(q,k):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(k))

PI=int((16*arctan(5,36)-4*arctan(239,11))*S)
assert 16*arctan(5,37)-4*arctan(239,10)<F(PI+1,S)
assert F(22,7)**58/factorial(58)<F(1,S)

def trace(a,b):
    # Absolute error < 512 in units of 1/S.
    assert 0<2*a<b
    t=2*a*PI//b
    u=t*t
    v=S
    z=S
    for k in range(2,57,2):
        v=(v*u)//(S*S*k*(k-1))
        z+=(-1 if k%4==2 else 1)*v
    return 2*S+2*z

def cert(P,Q,x):
    a,b=x.numerator,x.denominator
    if not (N<b<=10**15):return False
    p=P*P*S
    return ((trace(2*N*a-1,2*N*b)-512)*Q>p and
            (trace(2*N*a+1,2*N*b)+512)*Q<p)

def verify():
    fast=extra=0
    for Q in range(2,2981):
        for P in range(1,int(2*sqrt(Q))+1):
            if gcd(P,Q)!=1 or P*P==Q:continue
            x=F(acos(P/(2*sqrt(Q)))/pi).limit_denominator(10**8)
            if cert(P,Q,x):
                fast+=1
                continue
            import mpmath as m
            m.mp.dps=60
            x=F(str(m.acos(P/(2*m.sqrt(Q)))/m.pi)).limit_denominator(10**15)
            assert cert(P,Q,x),(P,Q,x)
            extra+=1
    print(fast+extra,'exact angular certificates;',extra,'needed high precision proposals')

def midrange():
    # upper bound log(B)<=k/10 via positive Taylor sums for exp(k/10).
    cap={k: sum(F(k,10)**i/factorial(i) for i in range(70)) for k in range(90,113)}
    T=list(range(65536))
    w=[0]*65536
    for i in range(2,len(T)):
        if T[i]==i:
            for j in range(i,len(T),i):
                T[j]-=T[j]//i
                w[j]+=1
    slack=100000
    for n in range(30031,65536):
        k=next(k for k,c in cap.items() if n//gcd(n,2)<c)
        cost=8+8*F(2236,100)*(F(k,20)+F(118,100))**2+F(2**(w[n]-1)*12+7,4)
        slack=min(slack,T[n]-cost)
    assert slack>0
    print('Midrange totient surplus greater than',int(slack))

if __name__=='__main__':
    midrange()
    verify()

def small():
    from math import isqrt,lcm,prod
    T=list(range(30031))
    pr=[[] for _ in T]
    for i in range(2,len(T)):
        if T[i]==i:
            for j in range(i,len(T),i):
                T[j]-=T[j]//i
                pr[j].append(i)
    checks=weak=0
    fails=[]
    for n in range(31,len(T)):
        d=T[n]//2
        W=2**(len(pr[n])-1)
        C=n if W==1 else prod(pr[n])**(W//2)
        assert d>=6 and 64*n*C < 2981**min(d-4,100)
        assert 805*C < 2981**min(d-6,100) or n in (36,42)
        target=64*10**15*n**(2**(len(pr[n])-1))
        for Q in range(2,2981):
            if Q**(d-4)>=target:break
            for P in range(1,isqrt(4*Q-1)+1):
                if gcd(P,Q)!=1:continue
                x=[0,1]
                for j in range(2,n+1):
                    x.append(P*x[j-1]-Q*x[j-2])
                checks+=1
                L,rem=divmod(abs(x[-1]),lcm(*(abs(x[n//p]) for p in pr[n])))
                assert rem==0
                t=L//gcd(L,n)
                if t<=64*Q**4:
                    weak+=1
                    if isqrt(t)**2==t:fails.append((P,Q,n,t))
    print(checks,'residual tests;',weak,'weak primitive parts;',len(fails),'squares')
    assert not fails
if __name__=="__main__":small()
