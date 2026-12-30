"""Stress the gcd sum, prime correction and 2/3 identity independently."""
from math import gcd
from random import Random

def mag(x,b):
    return min(x%b,-x%b)
def L(b,Z,M):
    return ((b*Z//M+1)//2)%2
def count(b,j,Z,M):
    return sum(mag(u*j,2*b)*M<=b*Z for u in range(1,b,2))

sums=0
for b in range(1,60,2):
    for j in range(1,b*2,2):
        for M in [53,73,105]:
            for Z in range(1,M,6):
                assert count(b,j,Z,M)%2==L(b//gcd(j,b),Z,M)
                sums+=1

rng=Random(320)
rows=edges=corrections=0
for M in [101*109,137*149,179*181]:
    for _ in range(100):
        Y=rng.randrange(1,900,2)
        Z=rng.randrange(1,M,2)
        t=rng.choice([11,13,17])
        g=rng.choice([1,3,5])
        positions=[y for y in range(1,Y+1,2) if gcd(y,M)==1]
        initial=sum(L(g*t//gcd(y,g),Z,M) for y in positions)
        change=sum(L(g*t//gcd(j,g),Z,M)^L(g//gcd(j,g),Z,M)
                   for j in positions if j*t<=Y)
        assert (initial+change)%2==sum(count(t*g,y,Z,M) for y in positions)%2
        rows+=1

    # Compare actual mixed hits with the boundary formula on each edge.
    Z=2*M//3
    if Z%2==0:Z-=1
    for t in range(5,35,2):
        for b,a in [(t,t+2),(t+2,t),(t,t+4),(t+4,t),(t+2,t+4),(t+4,t+2)]:
            assert gcd(a,b)==1
            for y in range(1,201,2):
                if gcd(y,M)>1:continue
                k=(b-a*y)*pow(M,-1,2*b)%(2*b)
                v=mag(k,2*b)
                real=mag(a*y+k*M,2*b*M)<=b*Z
                if 3*v==2*b:
                    assert b%3==0 and 3*y%b==0
                    n=3*y//b
                    sign=1 if k<b else -1
                    assert (a*n-3+sign*2*M)%6==0
                    assert real==(sign*a*n<=3*Z-2*M)
                    corrections+=1
                else:
                    assert real==(3*v<2*b)
                if a-b==2:
                    w=mag((b-2*y)*pow(M,-1,2*b),2*b)
                    assert ((3*v<2*b)^(3*mag(2*k,2*b)<2*b))==((3*w<2*b)^(3*v==2*b))
                edges+=1
print("Gcd identities, composite rows, mixed positions, ties:",sums,rows,edges,corrections)
