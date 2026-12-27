"""Count extendible two-colour matchings via an exterior-rooted tree test."""
from collections import Counter


def count(n,anchor=False):
    board={(x,y) for x in range(n) for y in range(n-x)}
    A,B,C=({(x,y) for x,y in board if (x-y)%3==i} for i in (2,0,1))
    if not len(A)==len(B)==len(C):return Counter()
    a={p:i for i,p in enumerate(sorted(A),1)}
    edges={}
    for x,y in B:
        edges[x,y]=[]
        for dx,dy in [(1,0),(0,-1),(-1,1)]:
            q=x+dx,y+dy
            if q in C:
                r=x-dy,y+dx+dy
                s=x+dx+dy,y-dx
                edges[x,y].append((q,a.get(r,0),a.get(s,0)))
    if anchor:
        # Match the third row middle to the left endpoint.
        edges[1,1]=[e for e in edges[1,1] if e[0]==(0,2)]
    parent=list(range(len(A)+1))
    def root(i):
        while i!=parent[i]:i=parent[i]
        return i
    ans=Counter()
    def rec():
        if not B:
            ans['trees']+=1
            return
        b=min(B,key=lambda p:sum(q in C for q,u,v in edges[p]))
        B.remove(b)
        for q,u,v in edges[b]:
            if q not in C:continue
            i,j=root(u),root(v)
            if i==j:continue
            parent[i]=j
            C.remove(q)
            rec()
            C.add(q)
            parent[i]=i
        B.add(b)
    rec()
    return ans

if __name__=='__main__':
    for n,v in enumerate([1,0,1,0,0,0,0,0,0,2,0,8,12,0,72]):
        w=count(n)['trees']
        half=count(n,True)['trees'] if n>=3 else None
        if n>=3:assert 2*half==w
        print(n,w,half,flush=True)
        assert w==v
