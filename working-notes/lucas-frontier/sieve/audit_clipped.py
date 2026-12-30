"""Direct overlap checks. Python 3, no dependencies. Run with assertions."""
from math import isqrt

def prime(x):
    return x >= 2 and all(x%j for j in range(2,isqrt(x)+1))

def pairs(p,q,K,e):
    H=q//K
    if e==1:
        yield H,1
        yield H+1,1
    else:
        yield H+H%2,1
    d=abs((q+p//2)%p-p//2)
    if d<=H and d%2 and d>1:
        r=next(i for i in range(3,d+1,2) if d%i==0)
        for g in range(H-r+1,H+1+(e-1)*r):
            if g%r and (e==1 or g%2==0):
                yield r,g

        g=H+(H%2 if e==2 else 0)
        from math import gcd
        for h in range(1,g):
            if gcd(h,g)==1:
                yield h,g

def odd_overlap(p,q,K,e):
    mod=p*q
    for h,g in pairs(p,q,K,e):
        u=h*pow(g,-1,q)%q
        seen=set()
        # y = ± representative of ux modulo q. Check both possible lifts.
        for x in range(1,K,e):
            if not x%p:
                continue
            a=pow(x,-1,p)
            z=u*x%q
            for y in (z,z-q):
                if abs(y)>=K or not y%p or (e==2 and not y%2):
                    continue
                v=y*a%p
                if (g*v-h)%p:
                    seen.symmetric_difference_update([v])
        if seen:
            v=min(seen)
            w=u+q*((v-u)*pow(q,-1,p)%p)
            # Verify chosen translate by actual multiplication modulo pq.
            S={x for x in range(1,K,e) if x%p}
            t=sum(min(w*x%mod,-w*x%mod) in S for x in S)
            assert t%2
            return h,g,w,t
    raise AssertionError((p,q,K,e))

if __name__=="__main__":
    total=0
    for H in range(1,9):
        p=next(j for j in range(150*(H+1)+1,10000) if prime(j))
        for e in (1,2):
            for L in (1,3,4):
                K=e*L*p
                for d in (-3,2,3,5):
                    for j in range(H*K+d+(p if d<0 else 0),(H+1)*K,p):
                        if prime(j):
                            odd_overlap(p,j,K,e)
                            total+=1
                            break
                q=next(j for j in range(H*K+2,(H+1)*K) if prime(j) and j%p not in (1,p-1))
                odd_overlap(p,q,K,e)
                total+=1
    assert odd_overlap(659,22409,6590,1)==(3,2,9848757,3)
    print(total+1,"direct checks passed")

    # Explicit example combining the long and short list restrictions.
    p, q = 105269, 5832724941037
    assert prime(p) and prime(q) and q%p not in (1,p-1)
    assert (p-1)//4 == 26317 and (p-1)%4 == 0
    assert pow(2,34,26317) == 26316 and q%7 == 1
    assert q//(p*p) == 526 and 150*527 < p
    print("Combined example checked",p,q)
