"""Regenerate four auxiliary coordinate lists from incidences. Uses SymPy."""
from pathlib import Path
from itertools import permutations
from math import lcm, gcd
import json
import sympy as sp

def short(N):
    log=Path('exceptions.log').read_text().splitlines()
    entry=next(v for v in log if v.startswith(f'candidate {N} '))
    _,_,s,u,r,*_=entry.split()
    g=[[ord(i)-97 for i in v] for v in s.split(',')]
    col={0:0,g[0][0]:1}
    for _ in range(N):
        for i,v in enumerate(g):
            if i not in col:continue
            for a in v:
                if a in col:
                    p=col[a]
                    for j in v[v.index(a):]+v[:v.index(a)]:
                        col[j]=p
                        p=3-col[i]-p
                    break
    F=[[],[]]
    for i,v in enumerate(g):
        for a,b in zip(v,v[1:]+v[:1]):
            if min(a,b)>i:
                F[(col[i]+1)%3==col[a]].append(tuple(sorted((i,a,b),key=col.get)))
    return F[int(u)],F[1-int(u)],int(r)

def reversed_order(N):
    h=N-7
    def mirror(t):
        return tuple(sorted(N-1-i for i in t))
    A=[(0,1,5),(1,2,6)]
    B=[(0,1,2),(1,3,5),(2,4,6)]
    U=A+[(i,i+2,i+7) for i in range(h)]+list(map(mirror,B))
    V=B+[(i,i+5,i+7) for i in range(h)]+list(map(mirror,A))
    def order(t):return tuple(sorted(t,key=lambda j:j%3))
    return list(map(order,U)),list(map(order,V)),h-1

def generate(n):
    N=n+5
    U,V,r=short(N) if n in (14,17) else reversed_order(N)
    R=U[r]
    M=sp.Matrix([[int(j in t) for j in range(N)] for t in U[:r]+U[r+1:]+[[i] for i in R]])
    X=M.inv()*sp.Matrix([1]*(N-3)+[0]*3)
    Q=lcm(*(int(x.q) for x in X))
    X=[int(x*Q) for x in X]
    for a,b,c in permutations([0,1,2]):
        tiles=[(X[t[a]],X[t[b]],Q-sum(X[j] for j in t)) for t in V]
        C=next(s for x,y,s in tiles if y==0 and x+s==Q and s>0)
        E=next(s for x,y,s in tiles if x==0 and y+s==Q and s>0)
        A=next(s for x,y,s in tiles if x==0 and y==0 and s>0)
        H=[t for t in tiles if t not in [(Q-C,0,C),(0,Q-E,E),(0,0,A)]]
        D=Q-C-E
        sizes=[s for x,y,s in H]
        if len(set(sizes))!=n or sizes.count(D)!=1 or -D in sizes:continue
        if len(set(map(abs,sizes+[A,Q-C,Q-E,Q])))!=n:continue
        print(n,Q,C,E,A,D)
        return [Q,C,E,A,H]
    raise ValueError('No suitable orientation',n)

if __name__=='__main__':
    data={n:generate(n) for n in [14,17,27,41]}
    Path('special.json').write_text(json.dumps(data)+'\n')
