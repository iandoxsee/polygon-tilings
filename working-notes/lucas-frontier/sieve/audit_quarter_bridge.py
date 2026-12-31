"""Exact finite checks of quarter-bridge.md. Run with Python 3.9+."""
from math import gcd, isqrt

def primes(n):
    return [i for i in range(2, n+1) if n % i == 0 and
            all(i % j for j in range(2, isqrt(i)+1))]

def F(r, x):
    return sum(x*j//r for j in range(r//4+1,r//2) if gcd(j,r)==1)%2

def quarter(m,b):
    d=1
    for p in primes(m):
        d *= p
    if b==2 and d==3:
        d=9
    r=m<<b
    e=d<<b
    seen={}
    for x in range(1,2*e,8 if b==2 else 2):
        key=gcd(x,d) if b==2 else x%d
        f=F(e,x)
        if key in seen and seen[key][0]!=f:
            y=seen[key][1]
            u=next(u for u in range(1,2*e,8 if b==2 else 2)
                   if gcd(u,e)==1 and (x*u-y)%(2*e)==0)
            scaled=x*(m//d)
            assert F(r,scaled)!=F(r,scaled*u)
            return
        seen[key]=f,x
    raise AssertionError((m,b))

def separated(m):
    q=max(primes(m))
    M=m
    while M%q==0:
        M//=q
    if 2*M>q+1:
        M=1
    Y=[y for y in range(1,m//2+1) if gcd(m,y)==1]
    J=[h for h in range(1,m) if (h-1)%M==0 and gcd(h,m)==1]
    missing=set(range(1,len(Y)))
    for u in range(3,2*m,2):
        if gcd(u,m)>1:
            continue
        for x in range(1,m):
            def bit(y):
                return (x*u*y//m-x*y//m)%2
            for h in J:
                s=0
                for i,y in enumerate(Y,1):
                    s^=bit(y)^bit(y*h)
                    if s:
                        missing.discard(i)
                if not missing:
                    return True
    return False

def check(m,a,P,Q):
    n=m<<a
    if n*n<=169*Q or P*P>=4*Q or gcd(P,Q)>1:
        return 0
    U=[0,1]
    for _ in range(2,n+1):
        U.append(P*U[-1]-Q*U[-2])
    w=abs(U[n])
    assert w
    for v in [P*P-4*Q]+[U[n//p] for p in primes(n)]:
        while gcd(w,v)>1:
            w//=gcd(w,v)
    assert isqrt(w)**2!=w,(n,P,Q)
    return 1

if __name__=="__main__":
    ms=range(5,102,2)
    for m in ms:
        for b in range(2,6):
            quarter(m,b)
    good=[m for m in ms if separated(m)]
    print('quarter tests',4*len(ms),'separated',len(good),'missing',sorted(set(ms)-set(good)))
    print('direct checks',sum(check(m,a,P,Q) for m in good if m<=39
          for a in range(1,5) for Q in range(4,65,4) for P in range(1,16,2)))
