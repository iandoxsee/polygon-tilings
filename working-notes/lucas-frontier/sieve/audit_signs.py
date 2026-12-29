"""Cross-check §2 and §3 at every cut in small examples. Python 3.10+, SymPy."""
from math import gcd,prod
from sympy import divisors,isprime,jacobi_symbol,legendre_symbol,mobius
from audit_blocks import S


def check(m,D,e):
    h=3*m
    q=2*h*D+e
    N=h*q
    assert isprime(q) and mobius(N) and m>=5
    # Work at the full reference Phi_N(2), keeping the actual embedding maps.
    R=prod(2**d-1 for d in divisors(N) if mobius(N//d)==1)
    R//=prod(2**d-1 for d in divisors(N) if mobius(N//d)==-1)
    assert R%8==7
    def reference(v,r):
        a=N//v
        assert gcd(v,r)==1
        return jacobi_symbol((2**(a*r%N)-1)*(2**a-1),R)
    level=1+(3+e)*q
    s=q+2
    r=(3*q+1)//2 if e==1 else (5*q+2)//3
    assert reference(3*q,level)*reference(3,level)==-1
    assert reference(q,s)==reference(q,r)==1
    assert legendre_symbol(s*r,q)==e
    if e==1:
        assert reference(3*q,r)*reference(3,r)==-1
    B=[0]*3
    prefixes=[tuple(B)]
    tot=lev=cuts=0
    for K in range(1,N//2+1):
        a,x=divmod(K,q)
        if gcd(K,h)==1:
            y=K%3
            v=S(3*q,K,level)^S(3,K,level)
            assert v==(y==e*(a+2)%3)
            u=S(q,K,s)^S(q,K,r)
            if e==1:
                u^=S(3*q,K,r)^S(3,K,r)
            else:
                assert u==((2*K//q-K)%3==1)
            if K%q==0:
                assert v==u==0
            lev^=v
            tot^=u
            B[y]^=1
        if K<h:
            prefixes.append(tuple(B))
        X1=B[e%3]^prefixes[a][1]
        X2=B[(2*e)%3]^prefixes[a][2]
        assert lev==(X2,0,X1)[a%3]
        if X1^X2==int(e<0) and lev:
            assert tot==0
            cuts+=1
    return cuts


if __name__=='__main__':
    assert __debug__
    for e in [-1,1]:
        checks=[]
        for m in range(5,50,2):
            if not mobius(3*m):
                continue
            for D in range(1,31,2):
                q=6*m*D+e
                if isprime(q) and 3*m*q<=70000 and (e<0 or q%8==3):
                    checks.append(check(m,D,e))
        print('Sign, field tests, cutoffs with required mass and level bit:',e,len(checks),sum(checks))
