from functools import cache
from math import gcd
from collections import Counter
from sympy import factorint,primerange
cnt=Counter()
@cache
def bits(n):
    idx=[j for j in range(n//6+1,n//2+1) if gcd(j,n)==1]
    return {h%n:sum(j*h//n for j in idx)%2 for h in range(1,2*n,2)}
for m in range(5,850,2):
    fs=factorint(m)
    q=max(fs)
    d=m//q**fs[q]
    # test old-prime cancellation where eligible
    if d>1 and q%d in (1,d-1):
        J=bits(m)
        for t in range(1,d):
            h=(m//d)*t
            for u in range(1,2*d,2):
                if gcd(u,d)>1:continue
                assert J[(u*h)%m]==J[h],(m,h,u)
                cnt["old"]+=1
    for M in range(5,m,2):
        if m%M:continue
        s=m//M
        if s==3 and M%3:a=3
        elif gcd(s,6)==1 and set(fs)==set(factorint(M)):a=1
        else:continue
        dom=bits(m);cod=bits(M);D=M//q**factorint(M)[q]
        for g in range(1,M):
            h=s*g;H=(g*a)%M
            assert (h%d==0)==(H%D==0)
            for u in range(1,2*m,2):
                if gcd(u,m)>1:continue
                assert dom[h]^dom[(h*u)%m]==cod[H]^cod[(H*u)%M],(m,M,g,u)
                cnt["remove3" if a==3 else "remove_power"]+=1
print(cnt,flush=True)
def J(p,x):
    return sum((j*x)//p for j in range(p//6+1,p//2+1))%2
for p in primerange(7,50000):
    r=1 if p%3==1 else -1
    t=p//6
    d=(p-r)&-(p-r)
    x=3 if d==2 else p+d
    assert J(p,x)==1
    if t%2:y=-1
    elif t%4:y=p+2
    else:
        h=p-p%24
        y=p+(h&-h)
    assert J(p,y)!=int(pow(y,(p-1)//2,p)!=1)
    cnt["prime"]+=1
print(cnt)
