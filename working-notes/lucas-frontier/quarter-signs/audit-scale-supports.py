"""Count indices accessible by the small-order bound on their odd squarefree support."""
from math import isqrt
def squarefree_divisors(m):
    p=3
    vals=[1]
    while p*p<=m:
        if not m%p:
            vals += [v*p for v in vals]
            while m%p==0:m//=p
        p+=2
    return vals if m==1 else vals+[v*m for v in vals]
def supports(B):
    ds=set()
    for f in range(1,(B*B).bit_length()):
        for m in (2**f-1,2**f+1):
            for d in squarefree_divisors(m):
                if 30<d<=B and 2**f<d*d:ds.add(d)
    return ds
def count(d,B):
    m=d
    ps=[2]
    for p in range(3,isqrt(m)+1,2):
        if m%p==0:
            ps.append(p)
            m//=p
    if m!=1:ps.append(m)
    def rec(b,i):
        if i==len(ps):return 1
        c=0
        while b:
            c+=rec(b,i+1)
            b//=ps[i]
        return c
    return rec(B//d,0)
if __name__=='__main__':
    ds=supports(10**9)
    for b in (1000,10000,10**5,10**6,10**7,10**8,10**9):
        good=[d for d in ds if d<=b]
        print(b,len(good),sum(count(d,b) for d in good))
    # Independently build the odd radical of every n up to a million.
    bound=10**6
    radical=[1]*(bound+1)
    for p in range(3,bound+1,2):
        if radical[p]==1:
            for k in range(p,bound+1,p):radical[k]*=p
    def small(n):
        if n<=30:return False
        v=1
        for _ in range(1,(n*n).bit_length()):
            v=2*v%n
            if v in (1,n-1):return True
        return False
    direct={n for n in set(radical) if small(n)}
    assert direct=={d for d in ds if d<=bound}
    assert sum(count(d,bound) for d in direct)==sum(d in direct for d in radical)
    print('independent radical sieve verified through',bound)
