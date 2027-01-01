"""Prime deletion for coefficients with missing primes among 3, 5.
The only inputs are modular powers, interval bits and binary cyclic shifts.
"""
from math import gcd
from functools import cache
from check_transfer import primes, test

@cache
def data(p):
    g=next(g for g in range(2,p) if all(pow(g,(p-1)//t,p)!=1 for t in primes(p-1)))
    n=(p-1)//2
    log=[0]*p
    a=1
    odd=g if g%2 else p+g
    f=0
    for k in range(n):
        log[a]=log[p-a]=k
        f|=((a^(a*g%p))&1)<<k
        a=a*g%p
    # T_p(g^i,odd) from the least-residue parity of g^i*j and g^(i+1)*j.
    # Multiply f by sum X^(-log(j)) using large enough blocks.
    w=(n+1).bit_length()
    pack=lambda it: sum(1<<(w*i) for i in it)
    prod=pack(i for i in range(n) if f>>i&1)*pack((-log[j])%n for j in range(p//4+1,p//2+1))
    prod+=prod>>(n*w)
    word=sum(((prod>>(i*w))&1)<<i for i in range(n))
    if p<200:
        for i in range(n):
            x=pow(g,i,p)
            assert word>>i&1==sum(x*j*odd//p-x*j//p for j in range(p//4+1,p//2+1))%2
    return log,word,(1<<n)-1

def works(p,possible):
    log,word,mask=data(p)
    n=(p-1)//2
    for t in possible:
        if not word:break
        if p==t:continue
        k=log[t%p]
        word^=((word>>k)|(word<<(n-k)))&mask
    return bool(word)

def peel(B,S):
    remaining=set(p for p in range(3,B+1,2) if primes(p)==(p,) and p not in S)
    print('Missing',S,'initial',len(remaining))
    while True:
        old=len(remaining)
        for p in sorted(remaining,reverse=True):
            if works(p,remaining|S|{2}):remaining.remove(p)
        print(len(remaining),end=' ',flush=True)
        if len(remaining)==old:break
    print(sorted(remaining))
    return remaining
if __name__=='__main__':
    assert __debug__
    assert peel(10000,{5})=={3}
    assert peel(10000,{3,5})==set()
    assert test(9,(5,))
    assert test(25,(3,))
    from check_transfer import terms,witness
    count=0
    for D in [5,15]:
        for v in range(1,14,2):
            q=D*v*v
            for p in range(4 if D==5 else 2,301,4 if D==5 else 2):
                if gcd(p,q)!=1 or p*p<=4*q:continue
                a=terms(p,q,120)
                for n in range(13,121):
                    assert witness(p,q,a,n),(p,q,n)
                    count+=1
    print('Direct arithmetic checks',count)
