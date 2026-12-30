"""Direct finite checks for quarter-neighbors.md. Standard library only."""
from math import gcd

def B(p,z):
    return int(p<4*(z%p)<3*p)

def G(p,q,e,b,s,z):
    if not s:
        return 0
    m=(1-e)//2
    C=(s*q//b+m)%p
    return int(0<(z+e*s*pow(b,-1,p)+m)%p<=C)

def audit(p,c,e):
    q=p*c+e
    count=[0,0,0]
    # The identities also apply when the example q is composite.
    for u in range(1,p):
        g=sum(G(p,q,e,8,a%8,u*a) for a in range(1,2*p,2) if p!=a)
        corr=sum(B(p,x)*B(p,8*u*x) for x in range(1,p//2+1))
        if u==1:
            first=(g+corr)%2
        assert (g+corr)%2==first
        count[2]+=1
    m=p*q
    for b in (4,8):
        for j in range(1,2*p,2):
            if j==p or (j*q+b)%p==0:
                continue
            v=-pow(j,-1,p)%p
            u=(v-e*pow(b,-1,p))%p
            actual=0
            for K in range(m//2+1):
                if K%p and K%q:
                    actual+=(j*q+b)*K//m
                J,t=K//q,K%p
                if t not in (J,p-1-J):
                    continue
                n=b*K//q
                T=J if e==1 else p-1-J
                H=sum(min(t,T)<(v*a)%p<=max(t,T) for a in range(1,n+1))
                correction=sum(G(p,q,e,b,a%b,a*u) for a in range(1,n+1) if a%p)
                key=(b,K)
                value=(actual+H+correction)%2
                assert value==constant.setdefault((p,q,key),value)
                count[b//4-1]+=1
    return count

constant={}
totals=[0,0,0]
for p in (7,11,13,17,19,23,29):
    for c in (2,6,10,14):
        for e in (1,-1):
            totals=[a+b for a,b in zip(totals,audit(p,c,e))]
print("Four-step sums, eight-step sums, full odd blocks:",*totals)
