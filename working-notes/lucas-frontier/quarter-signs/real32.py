"""Verify the finite residue of the norm bound. Python standard library only."""
from math import gcd, lcm, isqrt

def indices(n):
    return [j for j in range(2,n+1)
            if n%j == 0 and all(j%k for k in range(2,isqrt(j)+1))]

def test():
    small = []
    checks = 0
    for n in range(31,256):
        phi = sum(gcd(n,k)==1 for k in range(1,n))
        assert phi >= 12 and phi%2==0
        d = phi//2
        if 2**(d-4)>64*n:
            continue
        ps = indices(n)
        for P in range(1,23):
            for Q in range(-127,128):
                if not Q or gcd(P,Q)>1 or P*P<=4*Q:
                    continue
                Y = (P*P-4*Q if Q>0 else P*P)+abs(Q)
                B4 = max(P*P, 4*abs(Q))
                if 4*Y**d > n*B4**4:
                    continue
                checks += 1
                u = [0,1]
                for i in range(2,n+1):
                    u.append(P*u[-1]-Q*u[-2])
                L,rem = divmod(abs(u[n]),lcm(*(abs(u[n//p]) for p in ps)))
                assert not rem and L>=Y**d
                T = L//gcd(L,n)
                if 4*T<=B4**4:
                    assert isqrt(T)**2 != T
                    small.append((P,Q,n,T))
    print(checks, "normalized cases requiring the exact quotient")
    print("Exceptions to T > 64 B^4, all nonsquare:",small)
    assert small==[(1,-9,42,275773),(1,-2,42,337),(5,6,42,92233)]
if __name__=='__main__':
    test()
