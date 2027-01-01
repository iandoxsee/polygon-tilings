"""Finite checks of pair-detect.md. Python 3.10+, no external libraries."""
from itertools import combinations
from math import gcd,isqrt

cases=[(56,15,239,5,2),(232,15,59,29,12),(42,5,1559,5,2),(2,-5,2347,17,4),
       (2,-9,7,8,5),(2,-1,31,30,7),(2,5,19,5,2),(1,2,271,17,4)]

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))

def ch(x,l):
    r=pow(x,(l-1)//2,l)
    return -1 if r==l-1 else r

def terms(P,Q,n,l=None):
    t=[0,1]
    for _ in range(2,n+1):
        v=P*t[-1]-Q*t[-2]
        t.append(v%l if l else v)
    return t

def witness(U,n,p,q,D):
    z=abs(U[n])
    for u in [U[n//p],U[n//q],D]:
        while (g:=gcd(z,u))>1:z//=g
    return isqrt(z)**2!=z

def certificates():
    count=passed=old=0
    ps=[p for p in range(3,131,2) if prime(p)]
    for P,Q,l,d,r in cases:
        D=P*P-4*Q
        assert prime(l) and (Q*D)%l
        U=terms(P,Q,2*d,l)
        assert U.index(0,1)==d
        f=lambda k:ch(U[k%(2*d)],l)
        R=r if r%2 else r+d
        assert gcd(R,2*d)==1
        assert all(f(pow(R,j,2*d))==-f(pow(R,j+2,2*d)) for j in range(2*d))
        print("P Q l d r",P,Q,l,d,r)
        A=terms(P,Q,2500)
        for p,q in combinations(ps,2):
            if gcd(p*q,d)>1 or p*q>2500: continue
            for n in [p*q,p*p*q,p*q*q,p*p*q*q]:
                if n>2500 or n<=30:continue
                w=n//(p*q)
                C,rem=divmod(A[n]*A[w],A[p*w]*A[q*w])
                assert rem==0 and ch(C,l)==f(w)*f(p*w)*f(q*w)*f(n)
                if (p-q)%d==0 or (p+q)%d==0:
                    assert ch(C,l)==f(w)*f(p*p*w)
                if p%d in (r,d-r) and q%d in (r,d-r):
                    assert ch(C,l)==-1
                count+=1
                if C%q==0:
                    old+=1
                    assert (q-ch(D,q))%p==0
                if ch(C,l)==-1 and (D>0 or D%q and (q%p not in (1,p-1) or
                                     ch(q*ch(D,q),l)==1)):
                    assert witness(A,n,p,q,D)
                    passed+=1
    print("Cyclotomic signs",count,"old factors",old,"primitive checks",passed)

def signs():
    checked=0
    for P in range(1,12):
        for Q in range(1,33):
            if P*P>=4*Q or gcd(P,Q)>1 or Q==1:continue
            U=terms(P,Q,400)
            for d in range(13,400,12):
                if prime(d):
                    assert U[d]%4==(3 if Q%4==2 else 1)
                    checked+=1
    print("Nonreal residues",checked)

if __name__=='__main__':
    assert __debug__
    certificates()
    signs()
