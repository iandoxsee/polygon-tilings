"""Check the signed quotient bookkeeping separately from the reciprocity input."""
from math import gcd

def rep(x,n):
    return min(x%n,-x%n)

def unit(x,n):
    return gcd(x,n)==1

def odd(x,n):
    d=rep(x,n)
    return d if d%2 else n-d

def r(x,t,n):
    return int(rep(x*t,n)<rep(x,n))

def N(d,L,t):
    return sum(odd(y*t,d)<y for y in range(1,L+1,2) if unit(y,d))

def check():
    ledgers=short=0
    for M,q in [(5,11),(7,13),(11,23),(13,53),(19,37),(35,71),(55,109)]:
        m=M*q
        for u in range(2,min(28,m)):
            if not unit(u*(u*u-1),m): continue
            w=2
            H=range(1,(m+1)//2)
            total=sum(r(x,u,m)+r(x,w,m) for x in H if unit(x,m))
            assert total%2==0
            Ksum=0
            for K in range((m+1)//2):
                if unit(K,m):
                    Ksum+=r(K,u,m)+r(K,w,m)+r(K,u,M)+r(K,w,M)
                D=min(K%M,M-1-K%M)
                X,Y,Z=m-2*K-2,M-2*(K//q)-2,M-2*D-2
                assert (Ksum+sum(N(n,L,u)+N(n,L,w) for n,L in [(m,X),(M,Y),(M,Z)]))%2==0
                ledgers+=1
    for m in [101,203,299,389,511,703,901]:
        for a in range(1,24):
            for b in range(1,24):
                if a==b or gcd(a,b)>1 or not unit(a*b,m): continue
                for L in range(1,m//(a+b)+1,2):
                    if (a+b)*L>=m: continue
                    assert N(m,L,a*pow(b,-1,m))==int(a<b and a*b%2==1)*sum(unit(y,m) for y in range(1,L//b+1,2))
                    short+=1
    slopes=0
    for p in [101,389,613,787,997,2017]:
        for Z in range(5,p//4,2):
            for s in range(p//Z+1,min(2*p//Z,p//2)):
                f=lambda t:sum(t*y//p for y in range(1,Z+1,2))
                assert N(p,Z,2*s-1)==f(s)-f(s-1)
                assert f(s)==(Z+1)//2-(p//s+1)//2
                slopes+=1
    print('Signed comparisons, short slopes, reciprocal floor identities:',ledgers,short,slopes)

if __name__=='__main__':
    check()
