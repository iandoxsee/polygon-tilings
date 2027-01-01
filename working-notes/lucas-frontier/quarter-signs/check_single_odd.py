"""Close the finite range below the written nonreal prime-power and mixed bounds."""
from math import isqrt, gcd
from check_transfer import primes


def test(limit=256):
    groups=[]
    for n in range(31,13*limit+1):
        r=primes(n)
        odd=[p for p in r if p!=2]
        if len(odd)>1: continue
        # Linear at prime powers, mixed-binary otherwise.
        short=len(r)==1
        groups.append((n,r,2 if short else 1))
    total=pairs=ret=0
    for Q in range(2,limit+1):
        cut=[(n,r) for n,r,k in groups if k*n<=13*Q]
        if not cut: continue
        for P in range(1,isqrt(4*Q-1)+1):
            if gcd(P,Q)>1:continue
            pairs+=1
            U=[0,1]
            for _ in range(2,cut[-1][0]+1):
                U.append(P*U[-1]-Q*U[-2])
            for n,r in cut:
                v=abs(U[n])
                assert v
                # Every earlier common factor already divides some maximal proper
                # divisor term. Remove all powers and the discriminant.
                for w in [4*Q-P*P]+[U[n//p] for p in r]:
                    while (g:=gcd(v,w))>1:v//=g
                assert isqrt(v)**2!=v,(P,Q,n,v)
                # Cross-check separately using the cyclotomic quotient.
                a=U[n]*(U[n//r[0]//r[1]] if len(r)==2 else 1)
                b=U[n//r[0]]*(U[n//r[1]] if len(r)==2 else 1)
                assert a%b==0
                C=abs(a//b)
                ret+=int(gcd(C,n)>1)
                while (g:=gcd(C,n))>1:C//=g
                assert C==v
                total+=1
    print('Nonempty finite windows for |P|,Q:',pairs,'Q limit',limit,'indices tested',total,'returns',ret)


if __name__=='__main__':
    assert __debug__
    test()
