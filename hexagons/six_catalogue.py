"""Assemble the six-piece catalogue. Verify on elementary triangle centers and by distance matrices."""
from itertools import product
from collections import Counter
from math import gcd
import json
def change(p,k,m):
    x,y=p
    if m:x,y=y,x
    for _ in range(k):x,y=-y,x+y
    return x,y
def key(board,half=False):
    return min(tuple(sorted(tuple(sorted(change(v,k,m) for v in p)) for p in board))
               for k in range(1 if half else 6) for m in range(1 if half else 2))
def transform(polys,fn):
    return [list(reversed([fn(x,y) for x,y in p])) for p in polys]
def halves():
    # Upper half of side 2, oriented counterclockwise.
    tri=[(0,0),(2,0),(0,2)]
    def box(l,r,b,t):return [(l,b),(r,b),(r,t),(l,t)]
    xl=box(-2,-1,0,2);xr=box(-1,0,0,2)
    base=[[tri,xl,xr],[tri,box(-2,0,0,1),box(-2,0,1,2)],
          [tri,[(-2,0),(0,0),(-2,2)],[(0,0),(0,2),(-2,2)]],
          [xl,*transform([tri,xr],lambda x,y:(1-x-y,y))]]
    for p in base:
        yield p
        yield transform(p,lambda x,y:(-x-y,y))
def chords():
    unique={key(q,True):q for q in halves()}
    full={}
    for top,bot in product(unique.values(),repeat=2):
        p=top+[[(-x,-y) for x,y in poly] for poly in bot]
        full[key(p)]=p
    return len(unique),full

def dist(p,q):
    x,y=p[0]-q[0],p[1]-q[1]
    return x*x+x*y+y*y

def signature(p):
    # Distance matrices up to cyclic reindexing and reversal.
    n=len(p)
    return min(tuple(dist(p[(k+s*i)%n],p[(k+s*j)%n]) for i in range(n) for j in range(i))
               for k in range(n) for s in (-1,1))

def check(n,board):
    assert len(board)==6
    for p in board:
        for i,(x,y) in enumerate(p):
            a,b=p[i-1]
            assert max(abs(x),abs(y),abs(x+y))<=n
            assert (a==x or b==y or a+b==x+y) and (x,y)!=(a,b)
            for u,v in p:
                if (u,v) not in ((a,b),(x,y)):assert (x-a)*(v-b)>(y-b)*(u-a)
    # Centroids of both orientations of the triangular lattice, multiplied by three.
    count=[0]*6
    for i,j,r in product(range(-n,n),range(-n,n),(1,2)):
        u,v=3*i+r,3*j+r
        if max(abs(u),abs(v),abs(u+v))>=3*n:continue
        cells=[t for t,p in enumerate(board) if all((x-a)*(v-3*b)>(y-b)*(u-3*a)
                 for (a,b),(x,y) in zip(p,p[1:]+p[:1]))]
        assert len(cells)==1
        count[cells[0]]+=1
    assert count==[n*n]*6
    sig=list(map(signature,board)); labels=[sig.index(s) for s in sig]
    names=list(dict.fromkeys(labels))
    return ''.join('ABCDEF'[names.index(l)] for l in labels)

def main():
    half,cut=chords(); ans=[]
    def add(n,p,source):
        common=gcd(n,*(t for q in p for v in q for t in v))
        n//=common
        q=[[(x//common,y//common) for x,y in r] for r in p]
        labels=check(n,q)
        ans.append(dict(side=n,shapes=labels,source=source,polygons=q))
    for p in cut.values():add(2,p,'chord')
    print('Upper halves',half,'chord orbits',len(cut))
    masks={i:m.bit_count() for i,_,_,_,_,m in (map(int,l.split()) for l in open('six-bounds.txt')) if m}
    seen=set()
    for line in open('six-results.jsonl'):
        i,count,sols=json.loads(line)
        assert masks.pop(i)==count
        for distinct,n,p in sols:
            assert key(p) not in seen
            seen.add(key(p))
            add(n,p,i)
            assert len(set(ans[-1]['shapes']))==distinct
    assert not masks
    assert len(set((a['side'],key(a['polygons'])) for a in ans))==len(ans)
    ans.sort(key=lambda a:(a['side'],len(set(a['shapes']))))
    for i,a in enumerate(ans):print(i+1,a['source'],a['side'],a['shapes'])
    print('Total',len(ans),Counter((a['side'],len(set(a['shapes']))) for a in ans))
    with open('six-layouts.json','w') as out:json.dump(ans,out,indent=1)
if __name__=='__main__':main()
