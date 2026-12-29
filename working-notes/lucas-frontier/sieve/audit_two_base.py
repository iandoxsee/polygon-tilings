"""An independent arithmetic check for power-of-two indices."""
from math import gcd, isqrt

def missing(P,Q,N):
    # V_(N/2), repeated doubling by the trace recurrence.
    v,r=P,Q
    for _ in range(N.bit_length()-2):
        v,r=v*v-2*r,r*r
    assert v
    w=abs(v)
    w//=w&-w
    return isqrt(w)**2==w

def rule(P,Q,N):
    # The sign of U_(2j) gives the low bit of floor(2j theta/pi).
    K,u,v,r=0,1,P,Q
    for _ in range(N.bit_length()-1):
        u,v,r=u*v,v*v-2*r,r*r
        assert u
        K=2*K+int(u<0)
    if P%2==0:
        pos=(Q%4==1)==(P%4==2)
        return K==(0 if pos else N//2-1)
    if Q%4==0:return K==0
    if Q%4==3:return False
    if Q%4==1:return not any((j<=K)!=(3*j<N) for j in range(1,N//2,2))
    raise ValueError()

if __name__=='__main__':
    for a in range(3,10):
        N=2**a
        count=exceptions=0
        for Q in range(1,301):
            if Q%4==2:continue
            for P in range(1,isqrt(4*Q-1)+1):
                if gcd(P,Q)!=1 or P*P in (Q,2*Q,3*Q):continue
                count+=1
                if missing(P,Q,N):
                    assert rule(P,Q,N),(P,Q,N)
                    exceptions+=1
        print(N,count,exceptions)
