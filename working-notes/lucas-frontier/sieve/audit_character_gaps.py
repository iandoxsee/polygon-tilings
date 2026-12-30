"""Test the geometric statements without assuming any Lucas failure."""
from math import gcd, isqrt

def prime(q):
    return q>1 and all(q%k for k in range(2,isqrt(q)+1))

def test(M,q):
    m=M*q
    def mag(y):return min(y%m,-y%m)
    n=0
    for d in (0,2,3,4,6):
        for H in (2,3,5,8):
            L=[2+(2*j-1)*M if d==0 else 1-(2*j-1)*M if d==2
               else 1-d*M*j for j in range(1,H+1)]
            L=[a for a in L if a%q]
            # Compare the signed character to the shifted ordinary run.
            slope=2*M if not d else -d*M
            offset=2-M if not d else 1+M if d==2 else 1
            for i in range(H):
                b=offset+(i+1)*slope
                assert pow(b,q//2,q)==pow(slope,q//2,q)*pow(offset*pow(slope,-1,q)+i+1,q//2,q)%q
            c=m//d if d else 0
            for K in range(max(0,c-q//(36*H)-2),min(m//2,c+q//(36*H)+2)+1):
                if 36*H*abs(d*K-m if d else K)>q*(d or 1):continue
                if d==0:
                    for s in L:
                        A=lambda u:sum(mag(u*x)<=K for x in range(1,K+1) if gcd(x,m)==1)
                        assert A(s)==A(s*pow(2,-1,m))
                        n+=1
                else:
                    for x in range(min(K,c)+1,max(K,c)+1):
                        if gcd(x,m)>1:continue
                        for u in L:
                            assert (mag(u*x)<=K)==(K>=c or d==2)
                            n+=1
    return n

if __name__=="__main__":
    pairs=[(M,q) for M in (5,7,11,15,21,35,105)
           for q in range(7,3000,2) if q%M in (1,M-1) and prime(q)]
    print(len(pairs),"pairs,", sum(test(M,q) for M,q in pairs),"comparisons")
    assert [pow(u,120,241) for u in (-14,-29)]==[240,1]
