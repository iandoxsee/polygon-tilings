"""Direct checks for the prime witnesses and conductor reductions.
No reciprocity, elliptic curves, or horizontal counts are used here.
"""
from math import gcd
from functools import lru_cache

assert __debug__


@lru_cache(256)
def interval(m):
    return tuple(j for j in range(m//6+1, m//2+1) if gcd(j,m)==1)


def J(m,v):
    return sum(j*v//m for j in interval(m)) % 2


def E(m,h,u):
    assert m>1 and m%2 and h%m and u%2 and gcd(u,m)==1
    return J(m,h*u) ^ J(m,h)


def witnesses(p):
    r=1 if p%3==1 else -1
    D=(p-r) & -(p-r)
    nonzero=3 if D==2 else p+D
    t=p//6
    if p%4==3:
        different=-1
    elif t%4==2:
        different=p+2
    else:
        r=p%24
        assert r in (1,5)
        D=(p-r) & -(p-r)
        different=p+D
    return nonzero,different


def prime(n):
    return n>1 and all(n%d for d in range(2,int(n**0.5)+1))


def checks():
    count=0
    for p in range(7,30000,2):
        if not prime(p):
            continue
        a,b=witnesses(p)
        assert gcd(p,a)==gcd(p,b)==1 and a%2 and b%2
        assert J(p,a)==1
        assert J(p,b)!=(pow(b,p//2,p)!=1)
        count+=1
    print(count,'pairs of prime witnesses below 30000')
    assert J(25,3)==1 and J(25,7)==0 and pow(7,2,5)!=1

    reps=first=remove=0
    for m in range(5,650,2):
        for u in range(-5,30,2):
            if gcd(u,m)>1:
                continue
            for q in range(3,m,2):
                if m%q or not prime(q):
                    continue
                M=m//q
                for g in (-2,1,2,3,5,7,9):
                    if g%M==0:
                        continue
                    if q==3 and M%3:
                        assert E(m,3*g,u)==E(M,3*g,u)
                        first+=1
                    if q>3:
                        if M%q==0:
                            assert E(m,q*g,u)==E(M,g,u)
                            reps+=1
                        d=M
                        while d%q==0:
                            d//=q
                        if g%d==0:
                            continue
                        assert E(m,(m//d)*g,u)==E(d,g,u)^E(d,q*g,u)
                        if q%d in (1,d-1):
                            assert E(m,(m//d)*g,u)==0
                        remove+=1
    print(reps,'repeated-prime checks')
    print(first,'single-three checks')
    print(remove,'extra-prime removal checks')


if __name__=='__main__':
    checks()
