"""Prime projections via cyclic binary recurrence and five ratios."""
from functools import cache
from math import gcd,isqrt
def primes(n):
    return [p for p in range(7,n+1,2) if all(p%t for t in range(3,isqrt(p)+1,2))]
def pgcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length():a ^= b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
@cache
def data(p):
    n=(p-1)//2
    for g in range(2,p):
        a=1;logs={}
        for i in range(n):
            if a in logs:break
            logs[a]=logs[p-a]=i
            a=a*g%p
        if len(logs)==p-1:break
    assert len(logs)==p-1
    maps=[]
    for a in range(1,p-1):
        b,c=2*a+1,a+1
        if b!=p:
            x,y,z=logs[a],logs[b%p],logs[c]
            maps.append((x,y,(x-y)%n,z,(y-z)%n))
    return logs,maps
def kernel(p,S,t=2):
    logs,_=data(p)
    assert t in [2,4,8]
    op=3
    for s in S:op ^= op<<logs[s%p]
    j=logs[2]
    if t==4:op ^= op<<j
    if t==8:op ^= (op<<j)^(op<<(2*j))
    return pgcd(op,1|(1<<((p-1)//2)))
@cache
def ranktest(p,H):
    n=(p-1)//2
    d=H.bit_length()-1
    _,maps=data(p)
    E=[1<<i for i in range(d)]
    for i in range(d,n):
        b=H^(1<<d);v=0
        while b:
            v ^= E[i-d+(b&-b).bit_length()-1]
            b &= b-1
        E.append(v)
    basis={}
    for a,b,c,e,f in maps:
        v=E[a]^E[b]^E[c]^E[e]^E[f]
        while v and v.bit_length() in basis:v ^= basis[v.bit_length()]
        if v:basis[v.bit_length()]=v
        if len(basis)==d:return True
    return False
def cert(p,S,t=2):
    return ranktest(p,kernel(p,S,t))
def detect(p,S,t=2):
    pos=range(p//4+1,p//2+1)
    shifts=[1,t]
    for s in S:shifts+=[r*s for r in shifts]
    bits={sum(2*x*j*r//p for j in pos for r in shifts)%2 for x in range(1,(p+1)//2)}
    return len(bits)>1
if __name__=='__main__':
    assert __debug__
    for S in ((7,),(11,),(3,5),(7,11,13),(3,5,7,11)):
        ps=[p for p in primes(2000) if p not in S]
        for t in (2,4,8):
            good=[p for p in ps if cert(p,S,t)]
            assert all(detect(p,S,t) for p in good if p<160)
            print('prime projections',S,t,len(good),len(ps),'first inconclusive',[p for p in ps if p not in good][:10],flush=True)
        pq=[(p,q) for p in ps if p<=500 for q in ps if q<p]
        ok=[(p,q) for p,q in pq if cert(p,S+(q,)) or cert(q,S+(p,))]
        print('two primes',S,len(ok),len(pq),flush=True)
        for p,q in pq:
            if (p,q) in ok:continue
            m=p*q
            pos=[j for j in range(m//4+1,m//2+1) if gcd(m,j)==1]
            sh=[1,2]
            for s in S:sh+=[s*r for r in sh]
            def w(x):
                return sum(2*x*j*r//m for j in pos for r in sh)%2
            v=w(1)
            u=next((u for u in range(3,min(m,201),2) if gcd(u,m)==1 and w(u)!=v),None)
            print('residual',m,'direct witness x=2 u=',u,flush=True)
            assert u is not None

# Simultaneous sections without discarding other prime factors, section 3.
@cache
def full_data(p):
    n=p-1
    for g in range(2,p):
        log={pow(g,i,p):i for i in range(n)}
        if len(log)==n:break
    assert len(log)==n
    labels=[]
    for a in range(1,p-1):
        b,c=2*a+1,a+1
        if b==p:continue
        i,j,k=log[a],log[b%p],log[c]
        labels.append((i,j,(i-j)%n,k,(j-k)%n))
    return log,labels
@cache
def sections(p,H):
    n=p-1
    d=H.bit_length()-1
    if d==n:return False
    _,labels=full_data(p)
    E=[1]
    for i in range(1,n):
        v=E[-1]<<1
        E.append(v^H if v>>d else v)
    basis={}
    def red(v):
        while v and v.bit_length() in basis:v ^= basis[v.bit_length()]
        return v
    for row in labels:
        v=red(sum(E[k]<<(d*i) for i,k in enumerate(row)))
        if v:basis[v.bit_length()]=v
    return all(not red(E[i%2]^E[i]) for i in range(2,n))
def many(p,others,S,t=2):
    log,_=full_data(p)
    op=3
    for s in (S if t==2 else S+(t,)):
        v=s%p
        e=1
        while any(pow(s,e,q)!=1 for q in others):e+=1
        op ^= op<<log[pow(v,e,p)]
    H=pgcd(op,(1<<(p-1))|1)
    return sections(p,H)
if __name__=='__main__':
    for S in ((7,),(11,),(3,5),(7,11,13),(3,5,7,11)):
        ps=[p for p in primes(500) if p not in S]
        pq=[(p,q) for p in ps for q in ps if q<p]
        ok=[(p,q) for p,q in pq if many(p,(q,),S) or many(q,(p,),S)]
        extra=[(p,q) for p,q in ok if not (cert(p,S+(q,)) or cert(q,S+(p,)))]
        print("kept both coordinates",S,len(ok),len(pq),"additional",extra,flush=True)
