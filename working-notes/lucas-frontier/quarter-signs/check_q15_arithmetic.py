"""Finite sign checks for q15-arithmetic.md. No number field hypotheses tested."""
from math import gcd
from functools import cache

@cache
def upper(n):
    return tuple(j for j in range(n//4+1,(n+1)//2) if gcd(j,n)==1)

def T(n,x,u):
    return sum((x*j*u//n)-(x*j//n) for j in upper(n))%2

def neg(j):
    # Real character of Q(sqrt(15)), for a unit modulo 60.
    return (j%4==3)^(j%3==2)^(j%5 in (2,3))

def Q(h,j):
    return h<4*(j%h)<3*h

def turn(h,M,j):
    if M==h:return Q(h,j)
    return turn(h*2,M,j)^turn(h*2,M,j*(1+h//2))

def check():
    counts=[0]*4
    for m in (7,9,11,21,27,49,63,77):
        s=5 if m%3==0 else 15
        t=s*m
        for B in (4,8,16,32):
            L=B*t
            M=B*m
            js=[j for j in range(1,L//2) if gcd(j,L)==1]
            for u in range(1,75,2):
                if gcd(u,L)>1 or neg(u) or (B==4 and u%8!=1):continue
                for x in (1,3,7,9,11,13,21):
                    if gcd(x,s)>1 or x%m==0:continue
                    def sig(j):return ((j*x*u//L)^(j*x//L))&1
                    assert not sum(sig(j) for j in js)%2
                    assert not sum(sig(j) for j in js if neg(j))%2
                    counts[0]+=1
                    A=min(B,8)
                    N=A*m
                    # The dyadic turns give a translate by 1+2m up to sign.
                    h=1+2*m if B>8 else 1
                    b=x*pow(s*h,-1,2*N)%(2*N)
                    actual=sum(sig(j)*turn(N,M,j) for j in js)%2
                    assert actual==T(A*t,s*b,u),(m,B,u,x)
                    counts[1]+=1
                    if B==4:
                        # For X=w or iw the sign with its circular correction.
                        val=sum(sig(j)*(Q(m,j)^Q(M,(m+4)*j)) for j in js)%2
                        assert val==T(t,s*(x*pow(2*s,-1,m)%m),u),(m,u,x)
                        counts[2]+=1
            if B==8:
                for b in range(1,16,2):
                    for u in range(1,32,2):
                        if gcd(u,L)==1:
                            assert T(L,t*b,u)==0
                            counts[3]+=1
    print("Character, conductor folds, low critical, zero-stratum checks:",counts)

if __name__=="__main__":
    assert __debug__
    check()
