"""Certificates on odd quotients at 703, 915 and 949. Requires SymPy."""
from math import prod,gcd
from itertools import product
from pathlib import Path
from runpy import run_path
from sympy import factorint,primitive_root,primerange

helper=run_path(str(Path(__file__).with_name('inertia-primes.py')))
rank=helper['rank']
screen=helper['screen']

def tags(n):
    return [{pow(int(primitive_root(p)),j,p):j for j in range(p-1)} for p in factorint(n)]

def signatures(n,d,b):
    # cyclic quotient of degree d, conductor n
    pp=list(factorint(n))
    logs=tags(n)
    def tag(i):return sum(t[i%p]*w for t,p,w in zip(logs,pp,b))%d
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    assert all((p-1)*w%d==0 and w%d for p,w in zip(pp,b))
    assert tag(-1)==0 and {tag(i) for i in U}==set(range(d))
    a=next(i for i in range(1,2*n,2) if gcd(i,n)==1 and tag(i)==1)
    v=[sum(a*i//n for i in U if tag(i)==j)%2 for j in range(d)]
    r=d//3
    cols=[sum((v[(i+j)%d]^v[(i+j+r)%d])<<i for i in range(d)) for j in range(d)]
    assert rank(cols)==d-r
    print('signs',n,d,b,rank(cols),flush=True)

def cubic(n,b,aux,X):
    pp=list(factorint(n))
    logs=tags(n)
    def tag(i):return (logs[0][i%pp[0]]*b+logs[1][i%pp[1]])%3
    I=[[j for j in range(n) if gcd(j,n)==1 and tag(j)==i] for i in range(3)]
    def period(l):
        z=pow(int(primitive_root(l)),(l-1)//n,l)
        return [sum(pow(z,i,l) for i in row)%l for row in I]
    ls=[l for l in primerange(1000000,1500000) if l%n==1][:4]
    M=prod(ls)
    t=[(period(l),M//l*pow(M//l,-1,l)) for l in ls]
    v=[sum(a[i]*u for a,u in t)%M for i in range(3)]
    def norm(x):
        assert 2*(n*max(map(abs,x)))**3<M
        a=prod(sum(x[i]*v[(j+i)%3] for i in range(3)) for j in range(3))%M
        return min(a,M-a)
    B=2*n//9
    split=[l for l in primerange(B+1) if l not in pp and tag(l)==0]
    base=[l for l in split if l<=5]
    # Exact descent with all ramified primes allowed in the base.
    todo=set(split)-set(base)
    for r in range(1,13):
        for a,c in product(range(-r,r+1),repeat=2):
            z=norm([r,a,c])
            if not z:continue
            for p in pp:
                while not z%p:z//=p
            for l in split:
                if z==l:todo.discard(l)
                while not z%l:z//=l
        if not todo:break
    assert not todo,todo
    for x in X:
        a=norm(x)
        assert a
        for p in pp+base:
            while not a%p:a//=p
        assert a==1
    def row(l,i):
        P=period(l)
        def bit(x,j):
            z=sum(x[a]*P[(a+j)%3] for a in range(3))%l
            assert z
            return int(pow(z,l//2,l)==l-1)
        return sum((bit(x,j+i)^bit(x,j+i+1))<<(3*a+j) for a,x in enumerate(X) for j in range(3))
    m=rank(row(l,i) for l in aux for i in range(3))
    assert m==2*(1+len(base)),(m,base)
    print('cubic',n,b,B,len(split),base,'rank',m,flush=True)

def run915():
    p=61
    I,norm=helper['cyclic'](p,3)
    x=(-11,-9,-7)
    assert norm(x)==3 and 3 in I[0] and 5 not in I[0]
    rows=[]
    for l in primerange(100000):
        if l%915!=1:continue
        screen(915,5,l)
        z=pow(int(primitive_root(l)),(l-1)//p,l)
        V=[sum(pow(z,i,l) for i in row)%l for row in I]
        def bit(a):
            assert a%l
            return int(pow(a,l//2,l)==l-1)
        a=[bit(sum(t*V[(j+i)%3] for i,t in enumerate(x))) for j in range(3)]
        # N(real p / L) of the sine quotient for 2, lifted to 63.
        b=[bit(prod(1+pow(z,i,l) for i in row if 2*i<p)) for row in I]
        for j in range(3):
            rows.append(sum((t[(j+i)%3]^t[(j+i+1)%3])<<(i+3*k) for k,t in enumerate((a,b)) for i in range(3)))
        print(915,l,'rank',rank(rows),flush=True)
        if rank(rows)==4:return
    raise ValueError(915)

if __name__=='__main__':
    assert __debug__
    for p in (37,61,73):signatures(p,3,[1])
    for b in (3,6):signatures(703,9,[1,b])
    run915()
    certs={
        703:[[(1,-1,0),(2,-1,-1),(3,-1,-2)],[(1,-1,0),(8,5,6)]],
        949:[[(1,-1,0),(4,-1,-3)],[(17,16,16)]]}
    for n,tests in certs.items():
        aux=[l for l in primerange(300000) if l%n==1][:6]
        for l in aux:screen(n,3,l,248 if n==703 else 2)
        print(n,'split primes',aux,flush=True)
        for b,X in enumerate(tests,1):cubic(n,b,aux,X)
