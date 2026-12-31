"""Odd-support certificate. Run with Python 3.9+ and assertions on."""
from math import gcd,prod
from functools import lru_cache
from itertools import combinations

def primes(n):
    D=[]
    for p in range(3,n+1,2):
        if p*p>n: break
        if n%p==0:
            D.append(p)
            while n%p==0: n//=p
    return D+([n] if n>1 else [])

def collisions(p,T,b,H):
    '''W=p*T*H. Only H mod 4b matters.'''
    W=p*T*H
    D=[1]
    for d in primes(T):
        D += [d*z for z in D]
    @lru_cache(None)
    def counts(Y):
        return [sum((Y//d + p-1-((s*pow(d,-1,p)-1)%p))//p for d in D)%2
                for s in range(p)]
    @lru_cache(None)
    def ends(j):
        return counts((j*W-1)//(2*b))
    lost=set(range(1,p))
    for a in range(1,p):
        inv=pow(-4*a,-1,p)
        cross=0
        xs=[s for s in range(1,p) if (4*a*s//p)%2]
        for r in range(1,max(lost)+1):
            for u in range(max(1,(r-1)*b),r*b):
                if u%p:
                    s=(u*inv)%p
                    cross ^= ends(u)[s]
                    xs.append(s)
                else:
                    cross ^= sum(ends(u)[1:])%2
                    xs.extend(range(1,p))
            if r in lost:
                top=ends(r*b)
                if (cross+sum(top[s] for s in xs))%2:
                    lost.remove(r)
        if not lost:
            break
    return lost

def brute(p,T,b,H):
    W=p*T*H
    N=p*W
    def F(x,r): return sum(x*y+2*x*y//N for y in range(1,(r*W+1)//2) if gcd(y,N)==1)%2
    return {r for r in range(1,p) if len({F(b+2*a*W,r) for a in range(p)})==1}

def order(p,m):
    v,k=p%m,1
    while v!=1:
        v=(p*v)%m
        k+=1
    return k

def verify(p,T,B=20,verbose=False):
    from math import lcm
    left={0:set(range(1,p))}
    cycle=1
    for b in range(1,B+1):
        if b%p==0: continue
        L=order(p,4*b)
        period=lcm(cycle,L)
        if period>500: continue
        cache={}
        nxt={}
        for i,rr in left.items():
            for j in range(i,period,cycle):
                if j%L not in cache: cache[j%L]=collisions(p,T,b,pow(p,j,4*b))
                missing=cache[j%L]&rr
                if missing: nxt[j]=missing
        left=nxt
        cycle=period
        if verbose: print(b,cycle,left)
        if not left: return b,period
    return None

def base(N,q):
    """Direct prefix checks. Even a proper subset of the tests suffices."""
    M=N
    while M%q==0: M//=q
    if M>q+1: M=1
    Y=[y for y in range(1,N//2+1) if gcd(y,N)==1]
    missing=set(range(1,len(Y)))
    tests=0
    H=[h for h in range(1+M,N,M) if gcd(h,N)==1]
    # Spread multipliers around the circle, so even very short prefixes can be detected.
    H=H[::max(1,len(H)//35)]
    for u in [2+N]+[u for u in range(3,40,2) if gcd(u,N)==1]:
        for x in [1]+primes(N)+[N//v for v in range(2,13)]:
            if not 0<x<N: continue
            def s(y):
                return (u*x*y//N-x*y//N)%2
            for h in H:
                tests+=1
                acc=0
                for i,y in enumerate(Y,1):
                    acc^=s(y)^s(h*y)
                    if acc: missing.discard(i)
                if not missing: return tests
    raise AssertionError((N,len(missing),list(missing)[:5]))

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable assertions")
    checks=0
    for p in (3,5,7):
        for T in [3,5,7,15]:
            if T%p==0: continue
            for b in range(1,9):
                if b%p==0: continue
                for H in [1,p]:
                    assert collisions(p,T,b,H)==brute(p,T,b,H)
                    checks+=1
    print("Direct row checks",checks)
    S=(3,5,7,11,13,17)
    count=rays=maxb=maxperiod=0
    exceptions=[]
    for k in range(2,len(S)+1):
        for D in combinations(S,k):
            N=prod(D)
            q=max(D)
            base(N,q)
            count+=1
            for p in D:
                if p!=q:
                    m=N*p
                    while m//q<=q+1:
                        exceptions.append(m)
                        base(m,q)
                        m*=p
                b,period=verify(p,N//p,40)
                maxb=max(maxb,b)
                maxperiod=max(maxperiod,period)
                rays+=1
    print("Supports",count,"extra bases",exceptions,"rays",rays)
    print("Maximum b",maxb,"maximum final period",maxperiod)

    # Diagnostic checks of the Lucas consequences, independent of the sign certificate.
    from math import isqrt
    totals=[0]*4
    for Q in range(2,24):
        for P in range(1,2*isqrt(Q)+3):
            if P*P>=4*Q or gcd(P,Q)!=1: continue
            U=[0,1]
            for _ in range(2,1225):
                U.append(P*U[-1]-Q*U[-2])
            for m in (15,21,33,35,39,45,51,63,75,99,105,117,153):
                for a in range(4):
                    n=m<<a
                    c=2 if a==1 else 1
                    if P%2==0 or Q%4==0:
                        if n*n<=49*c*c*Q: continue
                        i=P%2
                    elif Q%2==0:
                        if a<2 or n<=13*(2 if a==2 else 1)*Q: continue
                        i=2
                    else:
                        if m%9 or n<=19*c*Q: continue
                        i=3
                    w=abs(U[n])
                    assert w
                    for v in [P*P-4*Q]+[U[n//p] for p in primes(m)+([2] if a else [])]:
                        while gcd(w,v)>1:
                            w//=gcd(w,v)
                    assert isqrt(w)**2!=w,(P,Q,n)
                    totals[i]+=1
    print("Direct recurrence samples by class",totals)
