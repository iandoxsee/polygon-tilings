"""Cross-checks for reachable-jacobi.md. No external packages."""
from math import gcd,isqrt
from check_box_sieve import homogeneous


def jacobi(a,n):
    assert n>0 and n%2
    a%=n
    t=1
    while a:
        while not a%2:
            a//=2
            if n%8 in (3,5):
                t=-t
        if a%4==n%4==3:
            t=-t
        a,n=n%a,a
    return t if n==1 else 0


def U(P,Q,n,m):
    a,b=0,1
    for bit in bin(n)[2:]:
        a,b=a*(2*b-P*a)%m,(b*b-Q*a*a)%m
        if bit=='1':
            a,b=b,(P*b-Q*a)%m
    return a


def verify():
    samples=0
    for P in range(1,10,2):
        for Q in range(P*P+1,P*P+120):
            R=Q-P*P
            if gcd(P,Q)!=1 or R%3==0 or Q%4 not in (2,3):
                continue
            for p in [5,7,11,17,19,53,107,163,487]:
                k=3
                s=1 if p%3==1 else -1
                while (p-s)%(3*k)==0:
                    k*=3
                c=homogeneous(P,Q,3*k)
                assert c%4==1 and jacobi(3*R,abs(c))==-1
                for e in (2,5,8):
                    t=U(P,Q,p**e,abs(c))*U(P,Q,p**(e-1),abs(c))
                    assert jacobi(t,abs(c))==-jacobi(s,abs(c))
                    samples+=1
    print('moving Jacobi comparisons',samples)
    assert all(199%j for j in range(2,isqrt(199)+1))
    for p,l,e0,sign in [(2,17,5,-1),(3,13,5,-1),(199,17,2,1)]:
        period=l*l-1
        assert U(1,50,period,l)==0 and U(1,50,period+1,l)==1
        if p==199:
            assert jacobi(p,l)==-1
        t=pow(p,e0-1,period)
        seen=set()
        while t not in seen:
            seen.add(t)
            assert jacobi(U(1,50,t,l)*U(1,50,p*t,l),l)==sign
            t=t*pow(p,3,period)%period
        print('base',p,'test',l,'exponents from',e0,'states',sorted(seen))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    verify()
