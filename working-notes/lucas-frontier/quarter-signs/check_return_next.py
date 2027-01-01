"""Integer checks for return-next.md. Pure Python 3.10+. No field libraries."""
from collections import Counter
from functools import cache
from math import gcd,isqrt,prod

@cache
def primes(n):
    a=[]
    for i in range(2,isqrt(n)+1):
        if n%i==0:
            a.append(i)
            while n%i==0:n//=i
    if n>1:a.append(n)
    return tuple(a)

def prime(n):return n>=2 and primes(n)==(n,)

@cache
def phi(n):
    return n*prod(p-1 for p in primes(n))//prod(primes(n))

@cache
def mobius(n):
    ds=[(1,1)]
    for p in primes(n):
        ds += [(d*p,-s) for d,s in ds]
    return ds

def lucas(P,Q,mod=None):
    @cache
    def pair(n):
        if n==0:return (0,1)
        a,b=pair(n//2)
        c=a*(2*b-P*a)
        d=b*b-Q*a*a
        if n%2:c,d=d,P*d-Q*c
        return (c,d) if mod is None else (c%mod,d%mod)
    return lambda n:pair(n)[0]

def exact(U,n):
    a=b=1
    for d,s in mobius(n):
        if s==1:a*=U(n//d)
        else:b*=U(n//d)
    c,r=divmod(a,b)
    assert not r
    return c

def mod_factor(P,Q,H,q,e,l):
    # Compute directly from U at all divisor corners. Track cancellations
    # by lifting to extra powers of l. No differentiation or fields.
    n=H*q**e
    U=lucas(P,Q,l**8)
    val=0
    c=1
    for d,s in mobius(H*q):
        x=U(n//d)
        assert x
        while x%l==0:
            x//=l
            val+=s
        c=c*pow(x,s,l)%l
    assert val==0
    return c

pairs=[(1,2),(2,5),(3,8),(2,-1),(5,2),(3,1)]
def main():
    stats=Counter()
    for P,Q in pairs:
        delta=P*P-4*Q
        U=lucas(P,Q)
        for q in range(7,88,2):
            if not prime(q) or P*Q*delta%q==0:continue
            H=next(h for h in range(1,q+2) if U(h)%q==0)
            assert H>2 and ((q-1)%H==0 or (q+1)%H==0)
            for e in [1,2]:
                n=H*q**e
                if n>50000: continue
                C=exact(U,n)
                assert C%q==0 and C%(q*q)
                assert isqrt(abs(C)//q)**2!=abs(C)//q
                stats['exact returns']+=1
                if C<0:stats['negative factors']+=1
        for l in [5,7,11]:
            if Q*delta%l==0:continue
            D=l*l-1
            f=lucas(P,Q,l)
            rank=next(i for i in range(1,l+2) if not f(i))
            for H0 in sorted({1,2,3,4,6,rank}):
                M=2*H0
                if M%l==0:continue
                for var in [False,True]:
                    if not var and (H0<=2 or H0==rank):continue
                    for eps in [-1,1]:
                        seen={}
                        for r in range(max(M,D)+1,2500,2):
                            q=M*r+eps
                            if not prime(r) or not prime(q):continue
                            H=H0*r if var else H0
                            for e in [1,2,1+phi(D)]:
                                c=mod_factor(P,Q,H,q,e,l)
                                key=(r%D,e%phi(D))
                                if key in seen:
                                    old,oldr=seen[key]
                                    assert old==c
                                    if r!=oldr:stats['distinct-r collisions']+=1
                                    else:stats['exponent collisions']+=1
                                seen[key]=(c,r)
                                stats['unit evaluations']+=1
                                if H0==rank:stats['derivative cases']+=1
                                if pow(delta,(l-1)//2,l)==l-1:stats['inert evaluations']+=1
                                if e==1 and H*q<10000:
                                    assert exact(U,H*q)%l==c
                                    stats['integer comparisons']+=1
                        for a,_ in seen:
                            char=lambda x: pow(x,(l-1)//2,l)
                            assert sorted(char(M*(a+k*D)+eps) for k in range(l))==[0]+[1]*(l//2)+[l-1]*(l//2)
                            stats['centered residue classes']+=1
    print(dict(stats))
    assert len(stats)==9 and min(stats.values())>0

if __name__=='__main__':
    assert __debug__
    main()
