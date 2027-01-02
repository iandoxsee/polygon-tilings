"""Verify degree-five and degree-seven reductions, Python 3.10+ with assertions.
First compile the auxiliary search: g++ -O3 -std=c++17 period-search.cpp -o /tmp/period-search
"""
from math import factorial,isqrt
from itertools import product
from subprocess import run
from pathlib import Path
from sys import argv

def primes(n):
    flags=bytearray(b'\1')*(n+1)
    for i in range(2,isqrt(n)+1):
        if flags[i]:
            flags[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if flags[i]]

def data(p,d):
    assert p in primes(p) and d in primes(d)
    G=[pow(2,i,p) for i in range(p-1)]
    assert len(set(G))==p-1 and (p-1)%d==0
    cosets=[G[i::d] for i in range(d)]
    def times(U,V):
        c=[0]*p
        for u in U:
            for v in V:c[(u+v)%p]+=1
        assert all(len({c[i] for i in w})==1 for w in cosets)
        return [c[w[0]]-c[0] for w in cosets]
    table=[[times(u,v) for v in cosets] for u in cosets]
    def norm(x):
        a=[[0]*d for _ in range(d)]
        for i,t in enumerate(x):
            if not t:continue
            for j,row in enumerate(table[i]):
                for k,b in enumerate(row):a[j][k]+=t*b
        # Fraction-free determinant. Only absolute values are needed.
        old=1
        for i in range(d-1):
            j=next(j for j in range(i,d) if a[j][i])
            a[i],a[j]=a[j],a[i]
            u=a[i]
            for j in range(i+1,d):
                v=a[j]
                for k in range(i+1,d):
                    val,rem=divmod(v[k]*u[i]-v[i]*u[k],old)
                    assert not rem
                    v[k]=val
            old=u[i]
        return abs(a[-1][-1])
    assert norm([1]*d)==1
    B=factorial(d)*p**(d//2)//d**d
    P=primes(B)
    split=[q for q in P if pow(q,(p-1)//d,p)==1]
    return table,norm,B,P,split,cosets

def descent(p,d,binfile,cut=500):
    table,norm,B,P,split,cosets=data(p,d)
    high=[q for q in split if q>cut]
    inputs=[p,d]+[a for m in table for row in m for a in row]+high
    result=run([binfile],input=' '.join(map(str,inputs)),stdout=-1,text=True,check=True)
    seen=set()
    for line in result.stdout.splitlines():
        q,*x=map(int,line.split())
        assert len(x)==d and q not in seen
        a=norm(x)
        assert a>0 and a%q==0
        a//=q
        for l in P:
            if a<q or l>=q or l*l>a:break
            while not a%l:a//=l
        assert a<q,(p,q,x,a)
        seen.add(q)
    assert seen==set(high),(len(seen),len(high),sorted(set(high)-seen)[:30])
    print(p,d,'Minkowski',B,'split',len(split),'strict descent',len(seen),'base',[q for q in split if q<=cut],flush=True)
if __name__=='__main__':
    assert __debug__
    for p,d in ((941,5),(827,7)):descent(p,d,argv[1] if len(argv)>1 else '/tmp/period-search')
