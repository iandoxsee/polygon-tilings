"""Finite checks of filtration, exact parity gap and forest selection. Python + SymPy."""
from math import gcd, prod, isqrt
from sympy import factorint, divisors, mobius
from functools import lru_cache

@lru_cache(None)
def fs(u):
    return {int(p):int(e) for p,e in factorint(int(u)).items()}

def rad(u):
    return prod(fs(u))

def sf(u):
    return prod(p for p,e in fs(u).items() if e%2)

def forest(n,D,P,Q,rank,U,J):
    H=prod(p**a for p,a in fs(n).items() if D%p==0)
    good=lambda p: (2*Q*(P*P-4*Q))%p!=0
    # U is long enough to determine the first rank of every good index prime.
    special=lambda p: good(p) and rank[p]==H and fs(U[H])[p]%2==0
    B=prod(p for p,e in fs(n).items() if D%p and e==1 and special(p))
    colors=[1,1]
    color={}
    vertices=sorted(p for p in fs(n) if D%p and B%p)
    for p in vertices:
        preds=[r for r in vertices if good(p) and rank[p]%r==0]
        color[p]=1-color[preds[0]] if preds else 0
        colors[color[p]]*=p**fs(n)[p]
    winner=int(colors[1]>colors[0])
    m=H
    for p in vertices:
        if color[p]==winner:
            e=fs(n)[p]
            m*=p**(e-e%2*special(p))
    assert n%m==0 and m%H==0 and m**3*B>=n
    for p in fs(m):
        if good(p) and D%p and m%rank[p]==0 and rank[p]%H==0:
            assert rank[p]==H
    for p,e in fs(U[m]).items():
        if good(p) and D%p and e%2 and rank[p]%H==0:
            assert J[rank[p]]%p==0
    return B

def check(P,Q,N):
    U=[0,1]
    delta=P*P-4*Q
    for i in range(N):
        U.append(P*U[-1]-Q*U[-2])
    U=list(map(abs,U))
    rank={}
    J=[1]*(N+2)
    for i in range(1,N+2):
        for p,e in fs(U[i]).items():
            if p not in rank:
                rank[p]=i
                if delta%p and e%2: J[i]*=p
    C=[1]*(N+1)
    counts=[0]*5
    for n in range(2,N+1):
        ds=list(map(int,divisors(n)))
        L=prod(C[d] for d in ds[:-1])
        C[n],rem=divmod(U[n],L)
        assert not rem
        p=max(fs(n))
        if J[n]==1:
            counts[0]+=1
            assert n%sf(C[n])==0
            assert (n<=12 or len(fs(sf(C[n])))<=1)
            correction=n if len(fs(n))==1 and n==p and delta%n==0 else 1
            assert correction*U[n]**2%(rad(U[n])**2*C[n])==0
        for D in ds:
            t=n//D
            I=[d for d in ds if d>1 and d//gcd(d,t)==D]
            b=prod(C[d] for d in I)
            a,z=1,1
            for e in map(int,divisors(D)):
                if mobius(e)==1: a*=U[n//e]
                if mobius(e)==-1: z*=U[n//e]
            assert a==b*z
            L=b//C[n]
            if J[n]==1:
                assert rad(n)*L%sf(b)==0
                assert rad(n)*b*L%rad(b)**2==0
                counts[1]+=1
            counts[2]+=1
            if D==rad(D):
                bad=forest(n,D,P,Q,rank,U,J)
                counts[3]+=int(bad>1)
            if t==p and D>2 and D%p and p>3:
                v=fs(C[D]).get(p,0)
                g=p if v and v%2==0 else 1
                assert sf(b)*(p if v%2 else 1)==J[n]*g*sf(C[D])
                counts[4]+=1
    return counts

if __name__=='__main__':
    results=[]
    for P in range(1,7):
        for Q in range(-5,7):
            if not Q or gcd(P,Q)>1 or P*P in [Q,2*Q,3*Q,4*Q]: continue
            results.append(check(P,Q,40))
    results.append(check(1,-1,105))
    results.append(check(1,2,70))
    print("Failures, failure filters, all filters, nonempty deletions, gap checks")
    print(*(sum(col) for col in zip(*results)))
    V=[2,2]
    for _ in range(13):
        V.append(2*V[-1]+V[-2])
    assert V[10]+1==7*31**2 and V[14]+1==7**2*4663
    n=72720
    assert [d for d in divisors(n) if d//gcd(d,n//30)==30]==[720,n]

