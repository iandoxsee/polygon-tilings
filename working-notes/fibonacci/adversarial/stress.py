"""Noncanonical paths, arbitrary signed endpoints, exact (10) before summing,
Möbius sums (9), logarithm periods by generator words.
Only standard library."""
from fractions import Fraction as F
from random import Random
from functools import lru_cache as cache
from math import gcd
from collections import Counter
stats=Counter()
rng=Random(314159)
@cache(None)
def s12(a,c): # 12 times Dedekind sum, reciprocity
    assert c>0 and gcd(a,c)==1
    if c==1:return 0
    a%=c
    return -3+F(a*a+c*c+1,a*c)-s12(c,a)
@cache(None)
def DH(v,i,j): # 12 times D_v
    def scaled(x):
        r=x%v
        return 2*r-v if r else 0
    return F(3*sum(scaled(i*x)*scaled(j*x) for x in range(v)),v)
def path(a,c): # backwards subtractive Euclid using neighbors to the left of endpoint
    start=(a,c)
    seq=[start]
    while c>1:
        u=-pow(a,-1,c)%c
        a,c=(a*u+1)//c,u
        seq.insert(0,(a,c))
    seq.insert(0,(1,0))
    for _ in range(7): # add arbitrary refining vertices before alternating
        j=rng.randrange(1,len(seq))
        seq.insert(j,tuple(map(sum,zip(seq[j-1],seq[j]))))
    for j in range(len(seq)-1,0,-1):
        if seq[j][0]%2 and seq[j-1][0]%2:
            seq.insert(j,tuple(map(sum,zip(seq[j-1],seq[j]))))
    assert all(x%2!=y%2 for (x,_),(y,_) in zip(seq,seq[1:]))
    if start[0]<0:stats["negative numerator"]+=1
    return seq
def check10(seq,v):
    a,c=seq[-1]
    assert c%v==0
    y=0
    for (x,i),(z,j) in zip(seq,seq[1:]):
        assert x*j-z*i==1
        y+=DH(v,i%v,j%v)
    d=0
    for (_,i),(_,j),(_,k) in zip(seq,seq[1:],seq[2:]):
        assert (i+k)%j==0
        d+=(gcd(j,v)**2-v*v)*((i+k)//j)
    p=v*(s12(a,c//v)-v*s12(a,c))
    assert y==p+3*v*(v-1)*(len(seq)-2)+d
    stats["equation 10"]+=1
    return y,-p
def weights(L):
    n=L
    w={L:1}
    for p in range(2,L+1):
        if n%p==0:
            w.update({m//p:-z for m,z in w.items()})
            while n%p==0:n//=p
        if n==1:break
    return w
def check9(L,seq):
    assert seq[-1][0]%2==1
    halfseq=[(a//2,c) if a%2==0 else (a,c*2) for a,c in seq]
    diff=period=0
    for v,z in weights(L).items():
        y,p=check10(seq,v)
        yy,pp=check10(halfseq,v)
        diff+=z*(y-yy)
        period+=z*(p-pp)
    assert period.denominator==1 and (period+diff)%16==0 and (diff/24).denominator%2==1
    stats['equation 9']+=1
    return period
# Phi computed recursively by Euclidean T^q S decomposition.
# For A with c>0, A=T^q S B where B=[[c,d],[qc-a,qd-b]],
# q=ceil(a/c), c_B>=0. Defect of S B is -3 if c_B>0, zero if c_B=0.
def phi(a,b,c,d):
    assert c>0 and a*d-b*c==1
    ans=0
    while c:
        q=-(-a//c)
        a,b,c,d=c,d,q*c-a,q*d-b
        ans+=q-(3 if c else 0)
    assert a==d==1
    return ans+b
def phase(L,a,b,c,d):
    w=weights(L)
    J=sum(v*v*e for v,e in w.items())
    def t(v):return phi(a,b*v,c//v,d)-phi(a,b*v//2,2*c//v,d)
    return sum(v*e*t(v) for v,e in w.items())-J*t(1)
for c in range(1,90):
    for a in range(-16,17):
        if gcd(a,c)!=1: continue
        seq=path(a,c)
        for v in range(1,c+1):
            if c%v==0:
                check10(seq,v)
for L in [15,21,35,45,63,75,105,135,225,315,385,405,525,675,945,1155]:
    for _ in range(9):
        c=2*L*rng.randint(1,5)
        while True:
            a=1+2*L*rng.choice([-3,-2,-1,1,2,3])
            if gcd(a,c)==1:break
        d=pow(a,-1,2*L*c)-rng.randrange(2)*2*L*c
        b=(a*d-1)//c
        seq=path(a,c)
        assert check9(L,seq)==phase(L,a,b,c,d)
        stats['Gamma(2L) period by generators']+=1
    DH.cache_clear()
print(stats)
