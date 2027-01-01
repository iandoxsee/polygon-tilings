"""Independent tests of the moving-window proof. Only Python standard library."""
from functools import lru_cache
from math import gcd, lcm, isqrt, prod

if not __debug__:
    raise SystemExit("Assertions must be enabled")

def prime(x):
    return x>=2 and all(x%i for i in range(2,isqrt(x)+1))

def factors(m):
    return [p for p in range(2,m+1) if m%p==0 and prime(p)]

def leaves(m):
    r=prod(factors(m))
    return [m//i for i in range(1,r+1) if r%i==0]

def mul(a,b,l):
    x,y,z,w=a
    h,i,j,k=b
    return tuple(t%l for t in (x*h+y*j, x*i+y*k, z*h+w*j, z*i+w*k))

@lru_cache(maxsize=50000)
def rec(P,Q,n,l):
    a=P,-Q,1,0
    b=1,0,0,1
    while n:
        if n%2:
            b=mul(a,b,l)
        a=mul(a,a,l)
        n//=2
    return b[2], (b[0]+b[3])%l

def face(P,Q,m,q,l):
    x=1
    for j in leaves(m):
        v=rec(P,Q,j,l)[1]
        x=x*rec(v,pow(Q,j,l),q,l)[0]%l
    return x

def symbol(y,l):
    b=pow(y,(l-1)//2,l)
    return -1 if b==l-1 else b

def prove_prime(q):
    # Lucas primality criterion with the complete factorization of q-1.
    h=q-1
    for p in range(2,168):
        if h%p:
            continue
        assert prime(p)
        while h%p==0:
            h//=p
        assert any(pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1
                   for a in range(2,300))
    assert h==1

def progression():
    old=[l for l in range(2,168) if prime(l)]
    A=lcm(*(l*(l*l-1) for l in old))
    q=1+27*A
    prove_prime(q)
    print("Certified prime",q)
    assert q%14==q%167==1 and rec(1,8,7,1000)[0]==833
    for l in old:
        assert face(1,8,7,q,l)==1
    # Direct modular recurrence, including cases where division is impossible.
    primes=[l for l in range(169,4001) if prime(l) and l%4==1 and symbol(q,l)==1]
    pairs=[(1,8),(1,5),(2,3),(3,2),(8,5),(3,-1),(56,15),(1,-1)]
    cert=[]
    for P,Q in pairs:
        for m in range(1,129):
            l=next(l for l in primes if symbol(face(P,Q,m,q,l),l)==-1)
            cert.append(l)
            if (P,Q,m)==(1,8,7):
                print("H=7, Y mod l, q mod l, l:",face(P,Q,m,q,l),q%l,l)
            assert all(symbol(t*face(P,Q,m,q,l),l)==-1 for t in (1,-1,q,-q))
    print("All four signs excluded:",len(cert),"cases. Largest auxiliary:",max(cert))

def audit_torus():
    cases={1:0,-1:0}
    for P,Q in [(1,8),(2,3),(1,-1),(3,2)]:
        for l in range(7,72,2):
            D=(P*P-4*Q)%l
            if not prime(l) or not D*Q%l:
                continue
            # Use the quadratic algebra even in the split case.
            typ=symbol(D,l)
            one=(1,0)
            times=lambda x,y: ((x[0]*y[0]+D*x[1]*y[1])%l,(x[1]*y[0]+x[0]*y[1])%l)
            diff=lambda x,y: ((x[0]-y[0])%l,(x[1]-y[1])%l)
            scale=lambda c,x: (c*x[0]%l,c*x[1]%l)
            def inv(x):
                return scale(pow((x[0]**2-D*x[1]**2)%l,-1,l),(x[0],-x[1]))
            def power(x,t):
                a=one
                while t:
                    if t%2:
                        a=times(a,x)
                    x=times(x,x)
                    t//=2
                return a
            a,b=scale((l+1)//2,(P,1)),scale((l+1)//2,(P,-1))
            ratio=times(a,inv(b))
            N=l-typ
            d=next(j for j in range(1,N+1) if power(ratio,j)==one)
            assert N%d==0
            for m in (1,2,3,4,5,6,7,9,12):
                if m>=min(l,d):
                    continue
                indices=leaves(m)
                for r in (1,3):
                    for t in range(N):
                        q=r+4*t
                        z=power(ratio,2*t)
                        u,v=times(power(a,r),z),times(power(b,r),inv(z))
                        word=one
                        for i in indices:
                            h=times(diff(power(u,i),power(v,i)),inv(diff(power(a,i),power(b,i))))
                            word=times(word,h)
                        y=face(P,Q,m,q,l)
                        assert scale(pow(Q,2*t*sum(indices),l),word)==(y,0)
                        shifted=face(P,Q,m,q+4*N,l)
                        assert shifted==y*pow(Q,2*N*sum(indices),l)%l
                        assert symbol(shifted,l)==symbol(y,l)
                        cases[typ]+=1
    print("Split and nonsplit substitution and period checks:",cases)

if __name__=="__main__":
    progression()
    audit_torus()
