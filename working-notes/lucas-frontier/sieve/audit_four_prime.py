from math import gcd,isqrt

def trace(A,Q,p):
    x,y=1,A*A-3*Q*Q
    for _ in range(3,p,2):
        x,y=y,(A*A-2*Q*Q)*y-Q**4*x
    return y

if __name__=='__main__':
    count=old=0
    for p in range(5,200,2):
        if any(p%d==0 for d in range(3,isqrt(p)+1,2)):continue
        M=(4**p+1)//5
        assert M%8==5 and M%7 in (1,2)
        for k in (0,p-2,p-1,p,p+1,2*p-1):
            assert sum(3*j>4*p for j in range(1,k+1,2) if j!=p)%2==0
        for Q in range(-50,51,4):
            for P in range(1,20,2):
                if gcd(P,Q)!=1:continue
                A=P*P-2*Q
                C=abs(trace(A,Q,p))
                assert (C%p==0)==(A%p==0)
                if C%p==0:old+=1
                while C%p==0:C//=p
                assert isqrt(C)**2!=C
                count+=1
    print(count,old)
