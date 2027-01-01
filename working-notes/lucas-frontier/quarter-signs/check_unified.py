"""Checks for unified.md. Exact integer and finite-field calculations only."""
from math import prod, gcd
from itertools import combinations
from functools import cache
from check_transfer import primes
from check_combined_lines import chi, prime


@cache
def cyclo(n):
    # Divide T^n-1 by all its lower cyclotomic factors over Z.
    f = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        u = cyclo(d)
        v = [0]*(len(f)-len(u)+1)
        for j in reversed(range(len(v))):
            v[j] = f[j+len(u)-1]
            for i,b in enumerate(u): f[i+j] -= b*v[j]
        assert not any(f)
        f = v
    return tuple(f)


def phi(n,t,l):
    v = 0
    for c in reversed(cyclo(n)): v = (v*t+c)%l
    return v


def exact(P,Q,n):
    # U at divisors only. Recurrence by binary powering.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c-Q*b*d, a*d+b*c+P*b*d
    def U(k):
        v = (1,0)
        for j in bin(k)[2:]:
            v = mul(v,v)
            if j=='1': v=mul(v,(0,1))
        return v[1]
    a=b=1
    factors=primes(n)
    for j in range(len(factors)+1):
        for s in combinations(factors,j):
            t=U(n//prod(s))
            if j%2: b*=t
            else: a*=t
    assert b and a%b==0
    return a//b


def audit():
    count=returns=old_multiple=0
    for P,Q in [(1,2),(1,-1),(4,3),(2,-1),(3,5),(4,7)]:
        tests=[]
        for l in range(5,200,4):
            if not prime(l) or Q%l==0: continue
            roots=[i for i in range(l) if (i*i-P*i+Q)%l==0]
            if len(roots)==2: tests.append((l,roots[0]*pow(roots[1],-1,l)%l))
        for p,q in combinations((5,7,11,13,17,19,23,29),2):
            for m in (1,2,3,4,6,8,9,12,18,25,27,30):
                r=prod(primes(m))
                if r>=p: continue
                C=exact(P,Q,m*p*q)
                assert gcd(C,m*p)==1
                if C%q==0:
                    returns+=1
                    old_multiple+=int(m>1)
                    assert q%(m*p) in (1,m*p-1)
                    for A in range(1,9):
                        for B in range(1,5):
                            h=B*q-A*p
                            if abs(h)+B<p:
                                assert abs(h)==B and A%m==0
                for l,g in tests:
                    if pow(g,m*p*q,l)==1: continue
                    G=pow(g,m//r,l)
                    score=prod(phi(r,pow(G,d,l),l) for d in (1,p,q,p*q))
                    assert chi(C,l)==chi(score,l)!=0
                    count+=1
    assert old_multiple>0
    print("Exact comparisons",count,"returns",returns,"with m>1",old_multiple)


def reflection():
    count=0
    for R in (43,79):
        s=4
        l=s*R+1
        assert prime(l)
        g=next(t for t in range(2,l) if pow(t,2*R,l)!=1 and pow(t,4,l)!=1)
        for m in (1,2,3,4,6,9,15,2**111*3**13,5**30):
            r=prod(primes(m))
            G=pow(g,m//r,l)
            gamma=pow(G,R*pow(R,-1,s),l)
            xi=G*pow(gamma,-1,l)%l
            f=[phi(r,pow(G,d,l),l) for d in range(l-1)]
            for A,B in ((2,1),(-2,3),(3,1),(-1,1),(1,1)):
                if abs(A)==B and m%2==0: continue
                a,b=1,(5 if A!=-1 else 3)
                u,v=-a*pow(B,-1,R)%R,-b*pow(A,-1,R)%R
                assert u!=v
                U,V=pow(gamma,a,l),pow(gamma,b,l)
                def score(x):
                    t=s*(x*pow(s,-1,R)%R)
                    p,q=a+B*t,b+A*t
                    return prod(f[d%(l-1)] for d in (1,p,q,p*q))
                for x in range(R):
                    if x in (u,v): continue
                    z=pow(xi,x-u,l)
                    args=(U*pow(z,B,l), V*pow(z,A,l)*pow(xi,A*(u-v),l),
                          U*pow(z,-B,l)*pow(xi,B*(v-u),l),V*pow(z,-A,l))
                    assert chi(prod(phi(r,t,l) for t in args),l)==chi(score(x)*score(u+v-x),l)!=0
                    count+=1
    print("Reflected scores",count)


if __name__=='__main__':
    assert __debug__
    audit()
    reflection()
