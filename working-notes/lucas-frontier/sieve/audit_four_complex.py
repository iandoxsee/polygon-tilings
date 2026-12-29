"""Direct Lucas recurrence, stripping old factors by gcd, without root or sign formulas."""
from math import gcd, isqrt, prod
from itertools import combinations


def isprime(n):
    return n > 1 and all(n % a for a in range(2, isqrt(n)+1))


def check(P, Q, targets):
    D = P*P - 4*Q
    u = [0,1]
    for i in range(2,max(targets)+1):
        u.append(P*u[-1] - Q*u[-2])
    for n in targets:
        rest = abs(u[n])
        assert rest
        for old in [D]+[u[n//r] for r in range(2,n+1) if n%r==0 and isprime(r)]:
            while (g := gcd(rest,old)) != 1:
                rest //= g
        assert isqrt(rest)**2 != rest, (P,Q,n)
        if (P,Q,n)==(3,20,33):
            v = [2*u[i+1] - P*u[i] for i in range(7)]
            assert (u[5],v[5],v[6])==(-59,3543,7409)
            assert u[3]%11==0 and pow(v[6],5,11)==10
            print("example new part", rest)
    return len(targets)


if __name__ == "__main__":
    m = [prod(S) for r in (2,3,4) for S in combinations(range(3,32,2), r)
         if all(map(isprime,S)) and prod(S)<=1250]
    T = {(a,b):0 for a in [1,2] for b in [True,False]}
    for Q in range(-40,41,2):
        if Q%8==0: continue
        for P in range(1,12,2):
            if gcd(P,Q)!=1:continue
            e=1 if Q%4 else 2
            targets=([4*i for i in m] if e==1 else [a*i for a in (1,2) for i in m])
            T[e,P*P<4*Q]+=check(P,Q,targets)
    print(len(m),T,sum(T.values()))
