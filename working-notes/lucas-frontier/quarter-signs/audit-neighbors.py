"""Independent recurrence and divisibility checks for neighbor-axis.md."""
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Use Python without -O")

def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))

def divs(n):
    return [d for d in range(1,n+1) if n%d == 0]

def factors(n):
    return [d for d in divs(n) if prime(d)]

def mat(a,b,l):
    u,v,w,x=a
    r,s,t,y=b
    return tuple(z%l for z in (u*r+v*t,u*s+v*y,w*r+x*t,w*s+x*y))

def rec(P,Q,n,l):
    a=(P,-Q,1,0)
    b=(1,0,0,1)
    while n:
        if n&1:
            b=mat(a,b,l)
        n//=2
        a=mat(a,a,l)
    return b[2], (b[0]+b[3])%l

def check_local():
    cases=zero=collide=both=0
    for l in range(3,62,2):
        if not prime(l):
            continue
        ps = [p for p in range(3,1000,2) if prime(p)]
        def cover(p,d):
            return p%d in (1,d-1)
        a = next((p for p in ps if cover(p,l-1) and not cover(p,l+1)),None)
        b = next((p for p in ps if cover(p,l+1) and not cover(p,l-1)),None)
        if a is None or b is None:
            a=b=next(p for p in ps if cover(p,l-1) and cover(p,l+1))
        H=prod({a,b})
        assert cover(a,l-1) and cover(b,l+1)
        q=next(t for t in ps if t>max(l+1,a,b))
        for ds in (divs(H),divs(2*H)):
            for P in range(l):
                for Q in range(l):
                    if not (P or Q):
                        continue
                    y=1
                    for j in ds:
                        _,v=rec(P,Q,j,l)
                        y=y*rec(v,pow(Q,j,l),q,l)[0]%l
                    assert pow(y,(l-1)//2,l)==1
                    cases+=1
                    zero+=Q==0
                    collide+=(P*P-4*Q)%l==0
                    both+=a!=b
    print("Full residue pairs:",cases,"Q=0:",zero,"equal roots:",collide,
          "separate factors:",both)

def witness(P,Q,n):
    keep={n//p for p in factors(n)}
    a,b=0,1
    old=abs(P*P-4*Q)
    for i in range(n):
        if i in keep:
            old*=a
        a,b=b,P*b-Q*a
    a=abs(a)
    assert a and old
    while (g:=gcd(a,old))!=1:
        a//=g
    return isqrt(a)**2!=a

def check_examples():
    # Scaled copies of (1,8) modulo 167, both return and no return at 43.
    count=hit=0
    for P in range(1,9):
        for i in range(9):
            Q=8*P**2+167*i
            if gcd(P,Q)!=1:
                continue
            assert rec(P,Q,7,167)[0]==0
            for q in (43,113):
                assert prime(q) and q%14==1 and q%5 in (2,3)
                assert pow(q,83,167)==166
                assert witness(P,Q,7*q)
                count+=1
                hit+=rec(P,Q,7,q)[0]==0
    for Q in (8,13368):
        assert Q%167==8
        assert (rec(1,Q,7,43)[0]==0)==(Q==13368)
        for a in (1,2):
            assert witness(1,Q,7*43**a)
            count+=1
            hit+=Q==13368
    print("Nonsquare after removal of old factors:",count,"returns:",hit)
    for P,Q,H,q,l in [(11,1104,91,547,5),(334473,32587558472,2263,1357801,17)]:
        assert gcd(P,Q)==1 and P*P<4*Q and Q%8==0 and prime(q)
        assert (P*P-4*Q)%q and (q-1)%H==0
        assert rec(P,Q,H,q)[0]==0
        assert all(rec(P,Q,j,q)[0] for j in range(1,H))
        assert pow(q,(l-1)//2,l)==l-1
        for d in (l-1,l+1):
            assert any(p%d in (1,d-1) for p in factors(H))
        if l==17:
            assert all(not all(p%d in (1,d-1) for d in (16,18)) for p in factors(H)+[q])
        print("Rank and cover checked:",(P,Q,H,q,l),"index:",H*q)

check_examples()
check_local()
