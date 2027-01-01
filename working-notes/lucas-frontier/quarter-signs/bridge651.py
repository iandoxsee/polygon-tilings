"""Cubic subfield test at 651. Python 3.10+, exact integer arithmetic."""
from math import gcd,isqrt,prod
from itertools import product
def prime(n):return n>1 and all(n%i for i in range(2,isqrt(n)+1))
base=[p for p in range(2,49) if prime(p)]
aux=[5209,26041,31249,36457,52081,62497]
def index(x,p):
    a=pow(x,(p-1)//3,p)
    return [pow(3,j*(p-1)//3,p) for j in range(3)].index(a)
def rank(vectors):
    rows={}
    for v in vectors:
        while v and v.bit_length() in rows:v ^= rows[v.bit_length()]
        if v:rows[v.bit_length()]=v
    return len(rows)
def label(p,abc):return sum(x*y for x,y in zip(p,abc))
def rotate(x):return x[1:]+x[:1]
def test(h,j):
    f=(7 if h else 1)*(31 if j else 1)
    def chi(a):return ((index(a,7)*h if h else 0)+(index(a,31)*j if j else 0))%3
    cosets=[[i for i in range(f) if gcd(i,f)==1 and chi(i)==u] for u in range(3)]
    # trace periods basis: convert exponents by CRT removing the two
    # rational sums at nonunits of the conductor.
    mu=1 if f==217 else -1
    def mul(u,v):
        c=[0]*f
        for x in cosets[u]:
            for y in cosets[v]:c[(x+y)%f]+=1
        t=c[0]
        for p in [7,31]:
            if f%p==0 and f!=p:
                assert len(set(c[p::p]))==1
                t-=c[p]
        assert all(len({c[i] for i in row})==1 for row in cosets)
        return tuple(c[row[0]]+mu*t for row in cosets)
    table=[[mul(a,b) for b in range(3)] for a in range(3)]
    def cross(x,y):
        return tuple(sum(x[a]*y[b]*table[a][b][i] for a in range(3) for b in range(3)) for i in range(3))
    def norm(x):
        result=cross(cross(x,rotate(x)),rotate(rotate(x)))
        assert len(set(result))==1
        return abs(result[0])
    # trace pairings
    d=[[mu*sum(v) for v in row] for row in table]
    assert sum(d[0][i]*(d[1][(i+1)%3]*d[2][(i+2)%3]-d[1][(i+2)%3]*d[2][(i+1)%3]) for i in range(3))==f*f
    splits=[p for p in base if f%p and chi(p)==0]
    maps={}
    for p in splits:
        for a,b in product(range(p),repeat=2):
            x=(a,b,(mu-a-b)%p)
            if all((x[i]*x[j]-label(x,table[i][j]))%p==0 for i in range(3) for j in range(3)):
                assert rotate(x)!=x
                maps[p]=x
                break
        assert p in maps
    for p in aux:
        assert prime(p) and (p-1)%651==0
        w=next(w for w in range(2,p) if pow(w,f,p)==1 and all(pow(w,f//q,p)!=1 for q in (7,31) if f%q==0))
        maps[p]=tuple(sum(pow(w,i,p) for i in row)%p for row in cosets)
    target=2*(1+len(splits))
    print('character',h,j,'conductor',f,'split',splits,'target',target,flush=True)
    vec=[]
    for size in range(1,14):
        for x in product(range(-size,size+1),repeat=3):
            if max(map(abs,x))!=size or x<=rotate(x) or x<=rotate(rotate(x)) or gcd(*x)>1:continue
            t=norm(x)
            if not t:continue
            vals={}
            for p in base:
                while t%p==0:
                    vals[p]=1-vals.get(p,0)
                    t//=p
            if t!=1:continue
            v=[0,0,0]
            for p in splits+aux:
                if p in splits and p in (3,7):continue
                if p in splits and p not in vals:
                    v=[8*w for w in v];continue
                y=maps[p];res=[label(row,x)%p for row in (y,rotate(y),rotate(rotate(y)))]
                if p in aux:
                    signs=[pow(a,(p-1)//2,p)==p-1 for a in res]
                elif res.count(0)!=1:break
                elif p in (3,7):continue
                else:signs=[a==0 and vals[p] for a in res]
                for k in range(3):
                    v[k]=v[k]*8+sum((signs[(i+k)%3]^signs[(i+k+1)%3])<<i for i in range(3))
            else:
                # Align blocks even for primes not dividing the norm
                vec.extend(v)
        print(size,rank(vec))
        if rank(vec)==target:return
    assert False

for h,j in [(1,0),(0,1),(1,1),(1,2)]:test(h,j)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions required")
    import sys,runpy
    from pathlib import Path
    path=Path(__file__).resolve().parent
    sys.path.insert(0,str(path.parent/'sieve'))
    import twelve,audit_twelve
    split=runpy.run_path(str(path/'twist-exclusion-supports.py'))['split']
    def check(n,t,r,l):
        assert n==651 and r==5 and l==aux[0]
        for v in aux:split(n,t,r,v)
    twelve.split=check
    twelve.audit(651,31,5,526,aux[0])
    audit_twelve.audit(651,31,5,526,aux[0])
