from itertools import product
from math import prod

def sf(n):
    ds=[]
    while n>1:
        for p in range(3,n+1,2):
            if p*p>n:
                ds.append(n)
                n=1
                break
            if n%p==0:
                while n%p==0:n//=p
                ds.append(p)
                break
    return ds
items=set()
for k in range(4,36):
    for sign in [-1,1]:
        P=sf((1<<k)+sign)
        for subset in product([0,1],repeat=len(P)):
            n=prod(p for p,x in zip(P,subset) if x)
            if 17<=n<=3_000_000:items.add(n)
for n in sorted(items):print(n)
