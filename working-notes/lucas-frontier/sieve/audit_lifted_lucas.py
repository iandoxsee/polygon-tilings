"""Check the arithmetic conclusions directly with integer Lucas recurrences."""
from math import gcd, isqrt
from audit_lifted_digits import primes

def test(P,Q,limit=256):
    u,v=[0,1],[2,P]
    floors=[0,0]
    for j in range(2,limit):
        u.append(P*u[-1]-Q*u[-2])
        v.append(P*v[-1]-Q*v[-2])
        assert u[j] and v[j]
        floors.append(floors[-1]+int((u[j]>0)!=(u[j-1]>0)))
    count=ex=small=0
    for q in primes(limit):
        N=q
        while N<7:N*=q
        while N<limit:
            for direction,sequence in [(1,u),(-1,v)]:
                count+=1
                C,rem=divmod(sequence[N],sequence[N//q])
                assert not rem and C
                C=abs(C)
                while C%q==0:C//=q
                assert C%2
                if isqrt(C)**2!=C:continue
                ex+=1
                if q<7:small+=1
                K=floors[N] if direction==1 else N//2-floors[N]-int(u[N]*v[N]<0)
                if P*Q%2:
                    K0=N//(3 if direction*Q%4==1 else 6)
                    assert abs(K-K0)<=int(q<7),(P,Q,N,direction,K,K0)
                    assert all((j<=K)==(j<=K0) for j in range(1,N//2+1) if j%q)
                else:
                    assert K in (0,N//2),(P,Q,N,direction,K)
            N*=q
    return count,ex,small

if __name__=='__main__':
    columns=[test(P,Q) for Q in range(1,101) if Q%4!=2
             for P in range(1,isqrt(4*Q-1)+1)
             if gcd(P,Q)==1 and P*P not in (Q,2*Q,3*Q)]
    print('sets of coefficients',len(columns))
    print('indices tested, missing cases, missing at small bases',list(map(sum,zip(*columns))))
