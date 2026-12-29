"""Cross-check the lower sign identities and arithmetic endpoints. Requires SymPy."""
from math import gcd
from sympy import cyclotomic_poly,primefactors
from check_comparison import data,unit_table,bit


def F(m,k,r):
    return sum(r*j//m for j in range(1,k+1) if gcd(j,m)==1)%2


def sequence(P,Q,n,p):
    N=n//2 if n%4==2 else n
    m=N//p
    repeat=m%p==0
    s=1 if repeat else pow(p,-1,2*m)
    norm,k0=data(P,Q,n)
    mod=abs(norm)
    if mod==1:return 0,0
    k=k0 if n==N else (N-k0-1)//2
    # Evaluate E_r(zeta^(p*s)) directly, including the odd norm contribution.
    t=(1 if n==N else -1)*(P*P-2*Q)*pow(Q,-1,mod)%mod
    prev,cur=2,t
    for _ in range(1,p*s):
        prev,cur=cur,(cur*t-prev)%mod
    ref=int(cyclotomic_poly(m,2))
    total=0
    for i,x in enumerate(unit_table(cur,mod,m)):
        r=2*i+1
        if gcd(r,m)>1:continue
        v=k%m
        if repeat:
            lhs=F(m,v,r)
            goal=0
        else:
            lhs=F(m,v,s*r)^F(m,v,s)^F(m,k//p,r)
            goal=bit(pow(2,-i,ref)*(2**r-1),ref)
        assert lhs==goal^bit(x,mod),(P,Q,n,p,r,lhs,goal)
        total+=1
    return total,total*int(gcd(mod,N)>1)


def corner(p,a,q):
    m=p**a
    n=m*q
    slopes=[1+2*n//p,1+2*n-2*n//p] if p>2 else [1,1+n//2]
    for t in range(p+1):
        k=n*t//(2*p)
        real=[]
        target=[]
        for r in slopes:
            real.append(sum(j*r//n+j*r//m+j//m for j in range(1,k+1) if j%p)%2)
            target.append(sum(2*pow(r,-1,v)>v for v in (n,n//p))%2)
        assert real[0]==real[1] and target[0]!=target[1],(p,a,q,t,real,target)
    return p+1


if __name__=='__main__':
    for repeated in (False,True):
        counts=[]
        for n in range(12,241):
            N=n//2 if n%4==2 else n
            if len(primefactors(N))==1:continue
            for p in primefactors(N):
                m=N//p
                if (m%p==0)!=repeated or (p==2 and not repeated):continue
                for P,Q in [(1,2),(3,10),(-1,6),(7,18)]:
                    counts.append(sequence(P,Q,n,p))
        print("repeated" if repeated else "singleton",sum(c for c,d in counts),
              "with index primes",sum(d for c,d in counts))
    cases=[(3,2),(3,3),(5,2),(5,3),(7,2),(11,2),(2,4),(2,5),(2,6)]
    print("boundary comparisons",sum(corner(p,a,h*p**a+sign) for p,a in cases
        for h in ([1,2,3] if p==2 else [2,4]) for sign in [-1,1]))
