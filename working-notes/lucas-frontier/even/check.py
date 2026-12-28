"""Cross-check the quarter signs and primitive supports by integer arithmetic.
No third-party packages are needed. This is supplementary to verify.cpp.
"""
from math import gcd,isqrt,prod
def jacobi(a,b):
    assert b>0 and b%2==1
    out=1
    while b>1:
        a%=b
        if a==0:return 0
        while not a%2:
            a//=2
            if b%8 in (3,5):out*=-1
        if a%4==b%4==3:out*=-1
        a,b=b,a
    return out

def trial(P,H,bound):
    assert P>2*abs(H) and P%4==0 and H%4==1 and gcd(P,H)==1
    U=[0,1]
    for n in range(2,bound+1):
        U.append(P*U[-1]-H*H*U[-2])
    # The homogeneous expression H^k(1+sum_{j=1}^k V_j(P/H)) is
    # prod_{1<d|2k+1} B_d^-. Replacing H by -H switches the signs.
    def half(H):
        v,w=2,P
        value=1
        prim={}
        for k in range(1,(bound+1)//2):
            value=H*value+w
            v,w=w,P*w-H*H*v
            n=2*k+1
            q,r=divmod(value,prod(x for d,x in prim.items() if n%d==0))
            assert q>0 and r==0
            prim[n]=q
        return prim
    neg,pos=half(H),half(-H)
    count=0
    history=P*P-4*H*H
    for n in range(1,bound+1):
        if n>=5 and n%2:
            B=neg[n]
            assert U[n]==prod(neg[d]*pos[d] for d in neg if n%d==0)
            assert gcd(B,H)==1 and B%2
            new=B
            while gcd(new,history)>1:new//=gcd(new,history)
            assert isqrt(new)**2!=new and gcd(new,U[n]//B)==1
            t=P*pow(H,-1,B)%B
            v,w=2,t
            for y in range(1,n//2+1):
                if gcd(y,n)==1:
                    c=sum(4*min(y*j%n,-y*j%n)>n for j in range(1,n//4+1) if gcd(j,n)==1)
                    assert jacobi(w,B)==(-1)**c
                    count+=1
                v,w=w,(t*w-v)%B
        history*=U[n]
    return count

if __name__=='__main__':
    pairs=[(p,h) for p in range(4,49,4) for h in range(-19,22,4) if 2*abs(h)<p and gcd(p,h)==1]
    total=sum(trial(p,h,121) for p,h in pairs)
    print(len(pairs),"coefficient pairs at every odd index from 5 through 121")
    print(total,"individual Jacobi signs matched the quarter formula")
