"""Exact arithmetic checks, independent of any Lucas failure."""
from math import gcd
from random import Random
from sympy import n_order

def mag(x,M):
    return min(x%M,-x%M)
p=1000000007
rng=Random(395)
totals=[0,0,0,0]
def trial(d,r,t,v):
    delta=rng.randrange(-500,501)
    Z=p*r//d+delta
    Z-=1-Z%2
    Y=rng.randrange(2,30)*2-1
    assert gcd(t,d)==1
    def raw(a,b,y):
        k=(b-a*y)*pow(p,-1,2*b)%(2*b)
        return int(mag(k,2*b)*d<b*r)

    def fold(a,b):
        assert gcd(a,b)==1 and (a+b)%2
        old=sum(raw(a,b,y) for y in range(1,Y+1,2))
        real=sum(mag(a*y+(b-a*y)*pow(p,-1,2*b)*p,2*b*p)<=b*Z for y in range(1,Y+1,2))
        correction=0
        if b%d==0:
            for n in range(1,d*Y//b+1):
                if b//d*n%2==0:continue
                for sign in (-1,1):
                    if (a*n-d+sign*r*p)%(2*d)==0 and sign*a*n<=d*Z-r*p:
                        correction+=1
        assert old+correction==real,(d,r,t,v,a,b,old,real,correction)
        totals[2]+=1
        totals[3]+=correction
        if a>b:
            c=abs(a-2*b)
            assert old==sum(raw(c,b,y) for y in range(1,Y+1,2))
    def lifted(L,lam):
        A=[2*lam] if L==1 else [(2*i+1)*t+lam*(v-t) for i in range(L)]
        total=0
        for a in A:
            b=L*t
            total+=sum(raw(a,b,y) for y in range(1,Y+1,2))
            while a>0 and b>0:
                fold(a,b)
                if a<b:a,b=b,a
                else:a=abs(a-2*b)
        totals[1]+=L
        return total%2
    h=0
    while d%(2**(h+1))==0:h+=1
    d0=d//2**h
    val=0
    for i in range(h):
        val^=lifted(2**i,2**i)
        if d0==1 and i==h-1:val^=(Y+1)//2%2
    if d0>1:
        j=int(n_order(2,d0))
        val^=lifted(2**(h+j),2**h)^((Y+1)//2%2)
    assert val==sum(raw(v,t,y) for y in range(1,Y+1,2))%2,(d,r,t,v)
    totals[0]+=1
for d in [2,3,4,5,6,7,8,9,10,12,14,15,16,20,24]:
    for r in range(1,d,2):
        if gcd(r,d)>1:continue
        for j in [3,4,5]:
            t=2*d*j-1
            trial(d,r,t,t+2)
            trial(d,r,t+2,t)
print('Syntheses, lifts, Euclidean checks, boundary additions:',totals)
assert min(totals)>0
