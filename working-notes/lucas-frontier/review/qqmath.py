from math import comb, gcd, isqrt, prod
from functools import cache
from sympy import mobius, totient, divisors, factorint
from sympy.external.ntheory import jacobi as js
from collections import Counter
from random import Random
rng=Random(7531)
stats=Counter()
@cache
def factors(n):return factorint(n)
@cache
def pr(n):return int(totient(n))
@cache
def mu(n):return int(mobius(n))
@cache
def R(a,n):
    g=n//gcd(a,n)
    return mu(g)*pr(n)//pr(g)
@cache
def coeff(D,m):
    r=pr(m)//2
    power=[r]
    def twist(x):
        if m==25:return 0 if x%5 else 5*js(x//5,D)
        t=m//D
        return R(x,t)*js(t*x,D)
    for j in range(1,r+1):
        a=sum(comb(j,l)*(twist(j-2*l) if j%2 else R(j-2*l,m)) for l in range(j+1))
        assert a%2==0
        power.append(a//2*D**((j+1)//2))
    C=[1]
    for i in range(1,r+1):
        a=sum((-1)**(j-1)*C[i-j]*power[j] for j in range(1,i+1))
        assert a%i==0
        C.append(a//i)
    return C
@cache
def idx(m):return [i for i in range(1,(m+1)//2) if gcd(i,m)==1]
@cache
def permutation(m,x,u):
    return (-1)**sum(j*x*u//m-j*x//m for j in idx(m))
@cache
def S(m,D,x,u):
    return (-1)**sum((int(4*j>m)+int(js(j,D)<0))*(j*x*u//m-j*x//m) for j in idx(m))
@cache
def refr(m,D,x,u):
    s=1
    for p in factors(D):
        if m==p or m==25:s*=js(u,p)**(pr(m)//4)
        else:s*=js(permutation(m//p,x,u) if x%(m//p) else u**(pr(m//p)//2),p)**((p-1)//2)
    return s
def test(P,h,D,m):
    Q=h*h*D
    C=coeff(D,m)
    def norm(h):
        return sum(a*P**(len(C)-i-1)*h**i for i,a in enumerate(C))
    L=norm(h);W=norm(-h)
    assert L>0 and W>0 and gcd(L,W)==1 and gcd(L,2*Q)==1
    u,v=0,1
    A={}
    for i in range(1,m+1):
        u,v=v,P*v-Q*u
        if i>1 and m%i==0:A[i]=u//prod(a for j,a in A.items() if i%j==0)
    assert A[m]==L*W
    q=max(factors(m));d=m//q
    if L%q==0:
        assert q*Q%m!=0 or D==d or d%D==0
        if stats['old']==0:print('old',P,h,D,m,q,d,L)
        stats['old']+=1
        assert Q%q and d%D==0 and ((q-1)%d==0 or (q+1)%d==0)
    Z=L
    while (g:=gcd(Z,m))>1:Z//=g
    t=(P**2*pow(Q,-1,L)-2)%L
    T=[2,t]
    for _ in range(m-1):T.append((t*T[-1]-T[-2])%L)
    assert T[m]==2%L
    stats['norms']+=1
    for _ in range(6):
        x=rng.randrange(1,m)
        x+=m*(x%2==0)
        u=rng.randrange(1,2*m,2)
        while gcd(m,u)>1:u+=2
        # xi_{2k} from xi_2 using 2k=x mod m
        y=(x+m)//2
        E=(1+sum(T[y*j%m] for j in range(1,u//2+1)))%L
        R0=refr(m,D,x,u)*js(permutation(m,x,u),h)
        if R0==-1:stats['negative reference']+=1
        assert js(E,L)*R0==S(m,D,x,u),(P,h,m,D,L,x,u,R0,js(E,L),S(m,D,x,u))
        stats['sign tests']+=1
        if len(factors(m))>1:
            if gcd(x,m)>1:stats['nonunit']+=1
            assert permutation(m,x,u)==1
        if L%q==0 and x%d:
            assert S(m,D,q*x,u)==1 and js(E,q) in (-1,1)
            Zy=(1+sum(T[q*y*j%m] for j in range(1,u//2+1)))%L
            assert E%q==Zy%q
            stats['old symbol checks']+=1
        elif L%q==0:
            assert (E-u)%q==0
    return Z
for D in (5,13,17,21,29,33,37,41,53,57,61,65,69,73,77,85,89,93,97,105,133,161,165,209):
    for m in range(D,226,2*D):
        if not (mu(m) or m==25):continue
        for h in (1,3,5,7):
            Ps=[P for P in range(4,300,4) if P*P>4*h*h*D and gcd(P,h*D)==1]
            for P in Ps[:8]:
                Z=test(P,h,D,m)
                if m==5:continue
                assert isqrt(Z)**2!=Z,(D,m,h,P,Z)
print(stats)
