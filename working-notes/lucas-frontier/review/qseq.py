from math import gcd, prod, isqrt
from sympy import divisors, factorint, mobius
from sympy.external.ntheory import jacobi
from collections import Counter
from random import Random
rand=Random(943215)
N=253
D=[divisors(n)[1:-1] if n else [] for n in range(N+1)]
F=[factorint(n) if n else {} for n in range(2*N+1)]
mf=[int(mobius(n))**2 if n else 0 for n in range(2*N+1)]
stats=Counter()
def sum_unit(t,B,u):
    v,w=2,t
    E=1
    for i in range(u//2):
        E+=w
        v,w=w,(t*w-v)%B
    return E%B
def quarter(P,H,m,B):
    t=(-P*pow(H,-1,B))%B
    q=max(F[m]); d=m//q**F[m][q]
    old=B%q==0
    if old: stats['old+']+=1
    V=[2,t]
    for j in range(m): V.append((t*V[-1]-V[-2])%B)
    assert V[m]==2%B
    for i in range(9 if not old else 17):
        x=rand.randrange(1,m); x+=m*(x%2==0)
        if i==2:x=d
        if i==3 and d>1:x=m//d
        if i==4:x=-1
        u=rand.randrange(1,2*m,2)
        while gcd(u,m)>1:u+=2
        E=sum_unit(V[x%m],B,u)
        y=sum((x*u*j//m)-(x*j//m) for j in range(m//4+1,m//2+1) if gcd(j,m)==1)
        assert jacobi(E,B)==(-1)**y,(P,H,m,B,x,u,E,y)
        stats['plus Jacobi']+=1
        if gcd(x,m)>1:stats['nonunit x']+=1
        if old and x%d:
            if jacobi(E,q)==-1 and not stats["nontrivial old"]:print("extra sign example",P,H,m,B,x,u,d,q,E%q,flush=True)
            stats["nontrivial old"]+=jacobi(E,q)==-1
            stats['old residue signs']+=1
        if old and x%d==0:
            assert (E-u)%q==0
            stats['u old residue']+=1
def four(P,H,M,B):
    t=P*pow(H,-1,B)%B; R=prod(F[M])
    for i in range(7):
        k=rand.randrange(1,2*M,2)
        while gcd(k,M)>1:k+=2
        u=pow(k,-1,M)
        E=sum_unit(t,B,k)
        Nbit=(mf[M]+sum(gcd(j,M)==1 for j in range(1,(2*u*R-1)//M+1)))%2
        NE=sum(k*j//M for j in range(1,M//2) if gcd(j,M)==1)%2
        D0=rep[M]
        result=(-1)**(Nbit+NE*(P%4==3))*jacobi(2,D0)**((k-1)//2)
        assert result==jacobi(E,B),(P,H,M,B,k)
        if k%(8 if R==2 else 4)==1: assert NE==0
        stats['four Jacobi']+=1
        if NE and P%4==3:stats['nontrivial infinity sign']+=1
rep={1:1}
for M in range(2,2*N+1):rep[M]=(2**M-1)//prod(rep[d] for d in divisors(M)[:-1])
def check(P,H,plus,sign):
    v,w=2,P
    u,z=0,1
    old=P*P-4*H*H
    Bp={}; A={}
    for n in range(2,N+1):
        v,w=w,P*w-H*H*v
        u,z=z,P*z-H*H*u
        A[n],r=divmod(z,prod(A[i] for i in D[n]))
        assert not r
        if n%2:
            X,r=divmod(w+2*H**n,(P+2*H)*prod(Bp[i]**2 for i in D[n]))
            B=Bp[n]=isqrt(X)
            assert not r and B*B==X
        else:B=A[n]
        if n>=5 and (not plus or n%2):
            g=B
            assert z%B==0 and gcd(B,2*H)==1
            while (a:=gcd(g,old))>1:g//=a
            assert g>1 and isqrt(g)**2!=g and gcd(g,z//B)==1,(P,H,n,B)
            M=n if plus else 2*n
            if g!=B:
                q=max(F[M]); d=M//q**F[M][q]
                assert B%q==0 and ((q-1)%d==0 or (q+1)%d==0)
                stats['removed old prime']+=1
            if sign:
                if plus: quarter(P,H,n,B)
                else:four(P,H,M,B)
            stats['all-odd' if plus else 'four']+=1
        old*=z
for plus in (True,False):
    pairs=[(P,H) for P in range(4 if plus else 5,145,4 if plus else 2) for H in (range(-71,72,4) if plus else range(2,72,4)) if P>2*abs(H) and gcd(P,H)==1]
    rand.shuffle(pairs)
    print(plus,len(pairs),flush=True)
    for i,(P,H) in enumerate(pairs):check(P,H,plus,i<16)
    print(stats,flush=True)
