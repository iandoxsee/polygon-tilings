from math import gcd
from sympy import mobius, divisors
from fractions import Fraction as F
from functools import lru_cache as cache
from collections import Counter
def saw(j,v):
    j%=v
    return 2*j-v if j else 0
@cache(100000)
def D(v,a,b):
    return F(sum(saw(x*a,v)*saw(x*b,v) for x in range(v)),4*v)
def s(n,c):
    return D(c,1,n%c)/c
def original(n,c):
    out=[]
    while c:
        out.append((n,c))
        b=(-pow(n,-1,c))%c
        n,c=(1+b*n)//c,b
    out.append((1,0))
    out.reverse()
    r=[out[0]]
    for n,c in out[1:]:
        a,b=r[-1]
        if a%2==n%2:r.append((a+n,b+c))
        r.append((n,c))
    return r
def halve(r):
    return [(a,2*b) if a%2 else (a//2,b) for a,b in r]
def path(r,v):
    assert all(a*d-b*c==1 for (a,b),(c,d) in zip(r,r[1:]))
    n,C=r[-1]
    Y=sum(D(v,b%v,d%v) for (a,b),(c,d) in zip(r,r[1:]))
    H=0
    for i,(a,b) in enumerate(r[1:-1],1):
        u,t=divmod(r[i-1][1]+r[i+1][1],b)
        assert not t and u*a==r[i-1][0]+r[i+1][0]
        H+=u*(gcd(b,v)**2-v*v)
    R=-12*v*(s(n,C//v)-v*s(n,C))
    assert R.denominator==1 and 12*Y==-R+3*v*(v-1)*(len(r)-2)+H
    return R,Y
def B(n,u):
    def h(x):return (saw(2*x,n)-saw(x,n))//2
    return sum(h(x)*h(x*u) for x in range(1,(n+1)//2))
def check(k,ns,cs):
    vs=[(v,int(mobius(k//v))) for v in divisors(k)]
    J=sum(mu*v*v for v,mu in vs)
    assert J%16==0
    first=None
    for n in ns:
        for j in cs:
            C=k*j
            if gcd(n,C)>1:continue
            r=original(n,C); r1=halve(r); r2=halve(original(n,2*C))
            P=Y=Q=Z=0
            for v,mu in vs:
                a,b=path(r,v); a1,b1=path(r1,v); a2,b2=path(r2,v)
                P+=mu*(a-a1)
                Q+=mu*(a1-a2)
                Y+=mu*(b-b1)
                Z+=mu*v*B(n,2*C//v)
                stats['unweighted']+=3
            assert (P+12*Y)%16==0 and P.denominator==1 and Q.denominator==1
            assert n*n*(P-Q)==J*(n*C+24*B(n,2*C))-24*Z
            assert P%8==Q%8==0 and (P-Q-8*Z)%16==0
            stats['pairs']+=1
            if P%16==8 and not first and n>1:
                first=(k,n,C,int(P),str(Y))
            if P%16==8:stats['witness']+=1
    print(first,flush=True)
stats=Counter()
for k in [17,31,47,79,97,113,127,193,223,241,257,15,21,33,35,55,65,77,105,165]:
    check(k,[1,3,5,7,9,11,13,17,19,23,25,27,29,31,37,41,43],[1,2,3,4])
print(stats)
