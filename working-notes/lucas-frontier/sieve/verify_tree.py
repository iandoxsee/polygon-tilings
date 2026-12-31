from itertools import combinations, permutations, product
from math import gcd, prod
from sympy import primerange, primitive_root
from sympy.ntheory.modular import crt

def low(p):return ((p-1)&(1-p))//2

def logs(p):
    g=int(primitive_root(p))
    return {pow(g,i,p):i%low(p) for i in range(p-1)}

def odd_path(P):
    for i,j in combinations(P,2):
        paths=[(i,)+t+(j,) for t in permutations(set(P)-{i,j})]
        if sum(all(pow(s,(p-1)//2,p)!=1 for s,p in zip(path,path[1:])) for path in paths)%2:
            return P.index(i),P.index(j)

def test(P):
    h=[low(p) for p in P]
    k=len(P)
    L=[logs(p) for p in P]
    edge=odd_path(P)
    if not edge:return
    i,j=edge
    def residue(d):return tuple(log[d%p] for log,p in zip(L,P))
    l=next((r for r,w in enumerate(residue(4)) if w%8==4),None)
    if l is None:return
    S=[]
    lin={0}
    for p in primerange(3,100):
        if p in P:continue
        b=sum((x&1)<<n for n,x in enumerate(residue(p)))
        if b not in lin:
            S.append(p)
            lin|={x^b for x in lin}
            if len(S)==k:break
    assert len(S)==k
    u=int(crt(P,[int(primitive_root(p)) if r==i else 1 for r,p in enumerate(P)])[0])
    m=prod(P)
    if u%2==0:u+=m
    a=set()
    for t in range(1,m//2+1):
        if (u*t//m)%2 and gcd(t,m)==1:
            a^={residue(t)}
    def coeff(alpha,a):
        return sum(all(y&x==y for x,y in zip(b,alpha)) for b in a)%2
    for alpha in product(range(k),repeat=k):
        if sum(alpha)<k-1:
            assert not coeff(alpha,a)
    mark=tuple(int(x!=j) for x in range(k))
    assert coeff(mark,a)
    def shift(x,y):return tuple((u+v)%w for u,v,w in zip(x,y,h))
    z=set()
    for b in a:z^={shift(c,tuple(-u for u in b)) for c in a}
    for p in [4]+S:z^={shift(c,residue(p)) for c in z}
    target=tuple(1+2*mark[r]+4*(r==l) for r in range(k))
    assert coeff(target,z)
    print(P,i,j,S,target)

for k in (2,3):
    for P in combinations([17,97,113,193,241],k):
        test(P)

for k in (2,3):
    for P in combinations([17,41,73,89,97,113], k):
        if 41 in P or 73 in P or 89 in P: test(P)
for p in [5,13,29,37,53,61]:
    for P in [(17,p),(17,41,p),(17,73,p)]:
        edge=odd_path(P)
        if edge and edge[1]==P.index(p):test(P)
