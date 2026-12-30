"""Test the non-dyadic synthesis, noncoprime slope pairs and terminal period."""
from math import gcd
from random import Random

def mag(a,b):
    return min(a%b,(-a)%b)

def run():
    rng=Random(721)
    M=2**127-1  # prime, larger than all arguments
    totals=[0]*5
    for d in range(3,34):
        g=d&-d
        f=d//g
        if f==1:
            continue
        for Y in [1,5,9,15]:
            R=next(k for k in range(3,5000,2)
                   if (2*k-1)%f==0 and all(k%j for j in range(3,Y+1,2)))
            H=2*R
            W=4*d*g*g*H
            N=W*d*(Y+2)*8
            assert all(gcd(H,j)==1 for j in range(1,Y+1,2))
            r=rng.choice([i for i in range(1,d,2) if gcd(i,d)==1])
            Z=(r*M)//d
            if Z%2==0:
                Z-=1
            for sign in [1,-1]:
                b=1+N+(1-sign)*d
                v=b+sign*2*d
                ys=range(1,Y+1,2)
                def word(a,b):
                    assert 0<a<M and 0<b<M
                    inv=pow(M,-1,2*b)
                    ans=0
                    for y in ys:
                        k=(b-a*y)*inv
                        z=mag(k,2*b)
                        assert d*z!=b*r
                        exact=mag(k*M+a*y,2*b*M)<=b*Z
                        assert exact==(d*z<b*r)
                        ans=(ans<<1)+exact
                        totals[0]+=1
                    return ans
                levels=[(1<<i,1<<i) for i in range(g.bit_length()-1)]
                levels.append((g*H,g))
                bits=(1<<len(ys))-1
                for L,lam in levels:
                    for j in range(L):
                        a,A=(2*j+1,sign*2*d*lam) if L>1 else (0,2*d)
                        h=gcd(L,a)
                        if h>1:
                            totals[1]+=1
                        delta=2*d*lam*L
                        first=word(a*b+A,L*b)
                        bits^=first
                        if a>L:
                            a,A=2*L-a,-A
                        assert first==word(a*b+A,L*b)
                        w,C=L,0
                        while a:
                            assert w>a>0 and abs(w*A-a*C)==delta
                            assert w*b+C>=N//2 and a*b+A>=N//2
                            n=(w+a)//(2*a)
                            w,C=w-2*n*a,C-2*n*A
                            if w<0 or (w==0 and C<0):
                                w,C=-w,-C
                            assert word(w*b+C,a*b+A)==word(
                                (w+2*a)*b+C+2*A,a*b+A)
                            w,C,a,A=a,A,w,C
                            totals[2]+=1
                        assert w==h and A==delta//h and A%(2*d)==0
                        assert W%(2*A)==0
                        assert word(w*b+C,A)==word(w*(b+W)+C,A)
                        totals[3]+=1
                assert bits==word(v,b)
                totals[4]+=1
    print("Position checks, noncoprime slopes, folds, paths, syntheses:",totals)

if __name__=="__main__":
    run()


def shared_prime_paths():
    # Only the shape of R is used here. Primality is needed upstream.
    paths = 0
    for i in range(12):
        g = 1 << i
        for k in [1, 2]:
            C = k*g
            if C % 2:
                continue
            R = 1001*2*C*g*g+1
            for j in range(1, 2*g, 2):
                for sign in [-1, 1]:
                    a, b = 2*g*R, j*R+sign*C
                    visited = False
                    while b:
                        if b == 2*C*g:
                            assert a % (2*C) in (C-1, C+1)
                            visited = True
                        if b < R//2:
                            assert visited
                            if b % g == 0 and b//g % 2:
                                assert b//g in (1,C-1,C+1)
                        a,b = b,abs((a+b) % (2*b)-b)
                    assert visited
                    paths += 1
    print("Shared-prime slope paths:", paths)


if __name__ == "__main__":
    shared_prime_paths()
