"""Finite checks of split-four.md. Standard Python, no asymptotic inference.
Ian Doxsee used Astra 6.3 extensively."""
from math import gcd, isqrt, prod
from functools import lru_cache

@lru_cache(None)
def primes(n):
    out = []
    p = 2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:
                n //= p
        p += 1
    return tuple(out+[n]) if n>1 else tuple(out)

def divisors(n):
    return [i for i in range(1,n+1) if n%i==0]

def dyadic(a,q):
    e = max(4,2**a)
    powers = [0 if q%4==1 else e//2] if q%2 else [e//4,3*e//4]
    shifts = [0] if a==0 else [2] if a==1 else range(1,e if q%2 else e//2,2)
    counts = set()
    for l in shifts:
        for u in powers:
            counts.symmetric_difference_update([(e//2-l-u)%e])
    # A pair (i,j) represents f^i+f^j, with zero denoting an absent term.
    if q%2 and a<=1:
        assert counts=={(2-shifts[0]-powers[0])%4}
        return (4,0) if 0 in counts else (2,4)
    if not q%2 and a==2:
        assert counts=={0,2}
        return (2,0)
    assert counts==set(range(1,e,2))
    return (1,2)

def ram(n,j):
    # Ramanujan sum modulo two, from the prime-power formula.
    return gcd(n,j)==n//prod(primes(n))

def wave(n):
    # sum x^j f(x) over primitive x in characteristic two.
    # T(j)+T(j-1)=c_n(j); inversion gives T(0)=phi(n)/2 mod 2.
    t=[sum(gcd(j,n)==1 for j in range(n))//2%2]
    for j in range(1,n):
        t.append(t[-1]^ram(n,j))
    assert t[0]^t[-1]==ram(n,0)
    return t

def trace_tests():
    checks = forced = 0
    for n in range(3,300,2):
        phi = sum(gcd(j,n)==1 for j in range(n))
        for d in [1,3,5,7,15,21,35]:
            if gcd(n,d)>1:
                continue
            M=n*d
            t,u=wave(M),wave(n)
            r=2**sum(n%(p*p)==0 for p in primes(n))
            for H in [(1,2),(4,0),(2,4),(2,0)]:
                powers = [h*b for h in H if h for b in (1,2)]
                direct=[d*pow(p,-1,M) for p in powers]
                down=[d*pow(p*s,-1,n) for p in powers for s in divisors(d)]
                bits=set()
                for j in range(1,n):
                    if gcd(j,n)>1:
                        continue
                    val=sum(t[j*i%M] for i in direct)%2
                    assert val==sum(u[j*i%n] for i in down)%2
                    checks+=1
                    bits.add(val)
                if phi>16*r*sum(divisors(d)):
                    assert bits=={0,1}
                    forced+=1
    return checks,forced

def uniform():
    rows = []
    for n in range(7,257,2):
        phi = sum(gcd(j,n)==1 for j in range(n))
        if phi > 16 * 2**sum(n%(p*p)==0 for p in primes(n)):
            continue
        w=wave(n)
        def contrast(b):
            return next(j for j in range(2,n) if gcd(j,n)==1
                        and (w[j]^w[j*b%n])!=(w[1]^w[b%n]))
        rows.append((n,contrast(2),contrast(4)))
    assert rows==[(7,2,3),(9,2,2),(11,2,2),(13,2,2),(15,4,2),
                  (17,2,2),(21,4,2),(25,3,2),(27,5,4),(45,2,2)]

    def g(m,e,i):
        return ram(m,i)^wave(m)[i*pow(e,-1,m)%m]
    for e,target in [(4,[0,1,0,1]),(8,[1,1,0,0])]:
        assert [g(5,e,1+j)^g(5,e,1+3*j) for j in range(1,5)]==target
    assert [g(3,16,i) for i in range(1,16,2)]==[1,1,0,1,1,0,1,1]
    assert (g(3,16,3)^g(3,16,1))!=(g(3,16,15)^g(3,16,5))

    # Illustration at (5,4), n=35.
    w=wave(35)
    assert [w[j*pow(2,-1,35)%35]^w[j*pow(8,-1,35)%35]
            for j in range(1,18) if gcd(j,35)==1]==[0,0,1,1,0,1,1,0,1,0,0,1]
    assert (4**35-1)*3//(4**5-1)//(4**7-1)==71*281*86171*122921
    print("uniform threshold tables and illustration OK")

def conductor(P,Q):
    a=abs(Q//4)*(1 if Q>0 else P*P-4*Q)
    d=1
    for p in primes(a):
        if p==2:
            continue
        while a%p==0:
            a//=p
            d=d*p if d%p else d//p
    return d

def screen():
    # Exact final-factor test, independent of the trace test.
    tested=eligible=fail=0
    latest=(0,None,None)
    for Q in range(-160,161,4):
        if Q%16==0:
            continue
        for P in range(1,42,2):
            disc=P*P-4*Q
            if disc<=0 or gcd(P,Q)!=1:
                continue
            d0=conductor(P,Q)
            a,b=0,1
            C=[1]
            for n in range(1,301):
                a,b=b,P*b-Q*a
                C.append(a//prod(C[d] for d in proper[n]))
                if n<3:
                    continue
                tested+=1
                c=C[n]
                while gcd(c,n)>1:
                    c//=gcd(c,n)
                bad=isqrt(c)**2==c
                if bad:
                    fail+=1
                    latest=max(latest,(n,P,Q))
                N=n//(n&-n)
                if n==18 and (P,Q)==(19,-136):
                    assert bad and C[n]==14867**2
                if n<=12:
                    continue
                assert not (bad and d0==1 and n>=25)
                D=d0//gcd(d0,N)
                E=(n//N)//(2 if Q%8==0 else 1)
                if N==1:
                    assert E<6*3*D//gcd(3,D) or not bad
                    continue
                assert E<2*N*D or not bad
                phi=N
                for p in primes(N):
                    phi=phi//p*(p-1)
                if phi>16*2**sum(N%(p*p)==0 for p in primes(N))*prod(1+p for p in primes(D)):
                    assert not bad
                    eligible+=1
    return tested,eligible,fail,latest

if __name__=="__main__":
    proper={n:[d for d in divisors(n) if d<n] for n in range(1,301)}
    uniform()
    print("dyadic tables",sum(bool(dyadic(a,q)) for a in range(17) for q in [-3,-2,-1,1,2,3]))
    print("traces / degree certificates",trace_tests())
    print("indices / degree certificates / failures / last (n,P,Q)",screen())
