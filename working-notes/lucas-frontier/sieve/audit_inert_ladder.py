"""Integer checks for inert-ladder.md. Python 3, no packages."""
from math import gcd, isqrt


def prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))


def matmul(x, y, l):
    a,b,c,d=x
    e,f,g,h=y
    return tuple(z%l for z in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))


def step(P,Q,j,l):
    m=(P,-Q,1,0)
    a=(1,0,0,1)
    while j:
        if j%2:
            a=matmul(a,m,l)
        m=matmul(m,m,l)
        j//=2
    return a


def UV(P,Q,j,l):
    a,b,c,d=step(P,Q,j,l)
    return c,(a+d)%l


def C(P,Q,j,p,k,l):
    s=2**max(0,j-1)*p**(k-1)
    u,z=UV(P,Q,s,l)
    M=pow(Q,s,l)
    if j==0:
        return UV(z,M,p,l)[0]
    # V_{sp}/V_s is the geometric sum on A,-B.
    # For p odd it depends only on (A-B)^2 and -M.
    D=(z*z-4*M)%l
    a,b=1,(D+M)%l
    for i in range((p-1)//2):
        a,b=b,(z*b*z-2*M*b-M*M*a)%l
    return a


def U(P,Q,n):
    a,b=0,1
    for _ in range(n):
        a,b=b,P*b-Q*a
    return a


def direct(P,Q,j,p,k):
    n=2**j*p**k
    a=abs(U(P,Q,n))
    b=abs((P*P-4*Q)*U(P,Q,n//p))
    if j:
        b*=abs(U(P,Q,n//2))
    while (d:=gcd(a,b))>1:
        a//=d
    assert a>0 and isqrt(a)**2!=a,(P,Q,n)


def main():
    ls=[0,11,7,191,1759,383]
    for d,l in enumerate(ls[1:],1):
        assert prime(l) and UV(1,6,2**d,l)[1]==0
        assert pow(-23,(l-1)//2,l)==l-1
    assert UV(1,6,3,17)[1]==0
    assert UV(1,6,6,13)[1]==0
    assert UV(233,64,3,47)[1]==0
    assert U(1,6,44)//U(1,6,22)//(-11)==-11*1131769
    assert prime(1131769)
    for n,l in [(3,5),(5,19),(7,29),(11,5059),(13,42509),(17,1609901),
                (19,379),(23,47),(29,1277),(6,17),(10,151),(14,1049),
                (22,43),(26,181)]:
        assert prime(l) and 23%l and U(1,6,n)%l==0 and U(1,6,n)%(l*l)
        assert all(U(1,6,i)%l for i in range(1,n))
    assert not any(UV(1,6,64,l)[1]==0 for l in range(2,1000) if prime(l))
    # An element of order m-1 modulo m proves m prime.
    m1,m2=51522049,256705388684544001
    assert 2*U(1,6,65)-U(1,6,64)==m1*m2
    for m,g,ps in [(m1,11,[2,3,3727]),(m2,13,[2,3,5,31,389,27718037])]:
        w=m-1
        assert pow(g,m-1,m)==1 and m%128==1 and pow(-23,(m-1)//2,m)==1
        for l in ps:
            assert prime(l) and w%l==0 and pow(g,(m-1)//l,m)!=1
            while w%l==0:
                w//=l
        assert w==1
    assert prime(1663) and UV(1,6,832,1663)[1]==0
    assert pow(-23,831,1663)==1662
    assert prime(4993) and 4993%3328==1665
    for j in (0,1):
        for k in (1,2,3):
            assert pow(C(1,6,j,4993,k,1663),831,1663)==1662
    counts=[0,0,0]
    for p in range(3,2000,2):
        if not prime(p):
            continue
        h=p//2
        H=h+(h%2)
        e=(H&-H).bit_length()-1
        for k in [1,2,3,8,19]:
            if p%4==3 and p**k>3:
                assert pow(C(233,64,0,p,k,47),23,47)==46
                counts[0]+=1
            for j in range(6):
                if j<2:
                    if p%128==1:
                        continue
                    if k==1:
                        if (2**j)*p<=30:
                            direct(1,6,j,p,k)
                        continue
                    l=ls[e] if h%2==0 else 13 if j and p==3 else 17
                else:
                    if p%2**(8-j) in [1,2**(8-j)-1]:
                        continue
                    l=ls[e+j-1]
                c=C(1,6,j,p,k,l)
                assert pow(c,(l-1)//2,l)==l-1,(j,p,k,l,c)
                assert C(1,6,j,p,k,4)==1
                if j==0 and p==23:
                    assert C(1,6,j,p,k,5)==4
                if j==2 and p==11 and k>=2:
                    assert C(1,6,j,p,k,8)==1
                counts[1]+=1
                if 2**j*p**k<=4000:
                    direct(1,6,j,p,k)
                    counts[2]+=1
    print("rank-six real checks, complex character checks, direct witnesses",counts)


if __name__=="__main__":
    main()
