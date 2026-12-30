"""Check the illustration, plus complete-strip congruences by direct overlaps."""
from math import gcd, isqrt


def count(p,q,K,e,h,g,a):
    m=p*q
    u=h*pow(g,-1,q)%q
    v=(h-q*pow(a,-1,p))*pow(g,-1,p)%p
    u+=q*((v-u)*pow(q,-1,p)%p)
    assert gcd(u,m)==1
    S={x for x in range(1,K,e) if x%p}
    direct=sum(min(u*x%m,-u*x%m) in S for x in S)
    strip=0
    for y in range(1-K,K,e):
        x,r=divmod(q+g*y,h)
        if not r and x%p==a and (e==1 or x%2):
            assert abs(x)<K
            strip+=1
    assert strip==direct
    return u,direct


if __name__=="__main__":
    assert count(11,1663,165,1,14,1,9)==(9992,3)
    n=0
    for p in (5,7,11,13):
        for e in (1,2):
            for L in (2,7,15):
                K=e*p*L
                for H in (10,20,30):
                    q=next((j for j in range(H*K+1,(H+1)*K) if all(j%d for d in range(2,isqrt(j)+1))),None)
                    if q is None:
                        continue
                    for h in range((5*H+3)//4,7*H//4+1):
                        if e==2 and h%2:
                            continue
                        for g in range(1,H//10+1):
                            if gcd(g,h)>1:
                                continue
                            for a in range(1,p):
                                if (h*a-q)%p:
                                    count(p,q,K,e,h,g,a)
                                    n+=1
    print(n,"comparisons plus illustration passed")
