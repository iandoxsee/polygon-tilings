"""Unlabelled networks and their directed face walks. Python 3.10+."""
from itertools import combinations, product, permutations
from functools import lru_cache

D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))

def connected(n,es):
    q={0}
    for _ in range(n):
        for i,j in es:
            if i in q or j in q:q.update((i,j))
    return len(q)==n

def graphs(n,e):
    # Mark entire isomorphism orbits in the finite list of labelled graphs.
    seen=set()
    for es in combinations(combinations(range(n),2),e):
        if es in seen or not connected(n,es):continue
        deg=[sum(i in edge for edge in es) for i in range(n)]
        if sum(max(3,d) for d in deg)>e+n+5:continue
        aut=[]
        for p in permutations(range(n)):
            key=tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in es))
            seen.add(key)
            if key==es:aut.append(p)
        yield es,deg,aut

@lru_cache(None)
def options(req,k):
    out=[]
    for s in combinations(range(6),k):
        if not set(req)<=set(s):continue
        if any((s[i]-s[i-1])%6>3 for i in range(k)):continue
        ext=set(s)-set(req)
        if any((r+3)%6 in ext for r in ext):continue
        out.append(s)
    return out

def faces(g):
    # g[i][d] = absent (-2), exit (-1), or neighboring vertex.
    # Traverse each face keeping the face on the left.
    nxt={}
    for i,row in enumerate(g):
        ds=[d for d,j in enumerate(row) if j!=-2]
        for k,d in enumerate(ds):nxt[i,d]=ds[k-1]
    used=set()
    external=[];internal=[]
    for (i,d) in nxt:
        if g[i][d]!=-1:continue
        # initial dart goes inward from the boundary
        v,r=i,d
        path=[(i,(d+3)%6)]
        while True:
            t=nxt[v,r]
            if (v,t) in used:return
            used.add((v,t))
            path.append((v,t))
            w=g[v][t]
            if w<0:break
            v,r=w,(t+3)%6
        external.append(path)
    for i,d in nxt:
        if (i,d) in used:continue
        v,t=i,d;path=[]
        while (v,t) not in used:
            used.add((v,t))
            path.append((v,t))
            w=g[v][t]
            v,t=w,nxt[w,(t+3)%6]
        assert (v,t)==(i,d)
        if sum((a[1]-b[1])%6 for a,b in zip(path,path[-1:]+path[:-1]))!=6:return
        internal.append(path)
    if len(external)+len(internal)!=6:return
    for path in external:
        # consecutive turns lie in {0,1,2}; the exterior arc lift is 3 minus these turns
        turn=sum((a[1]-b[1])%6 for a,b in zip(path[1:],path))
        if turn>4:return
        if turn==0:return # full chord
    # each exterior arc follows the next, in a single circular walk
    arcs={(p[0][0],(p[0][1]+3)%6):p[-1] for p in external}
    x=next(iter(arcs))
    while x in arcs:x=arcs.pop(x)
    if arcs:return
    return external,internal

def patterns(n,b):
    for es,deg,aut in graphs(n,n+5-b):
        # generate edge directions then fill in exits
        def degrees(i,left):
            if i==n:
                if left==0:yield ()
                return
            for k in range(max(3,deg[i]),min(6,left-3*(n-1-i))+1):
                for t in degrees(i+1,left-k):yield (k,)+t
        for ks in degrees(0,2*len(es)+b):
            if any(tuple(ks[i] for i in p)<ks for p in aut):continue
            syms=[p for p in aut if all(ks[p[i]]==ks[i] for i in range(n))]
            adj=[{} for i in ks]
            def build(k,mirror):
                if k==len(es):
                    # canonical internal directions under relabelling and D6
                    ordered=tuple(adj[i][j] for i,j in es)
                    equiv=[]
                    for p in syms:
                        ds=tuple(adj[p[i]][p[j]] for i,j in es)
                        for m in (1,-1):
                            key=tuple((m*(d-ds[0]))%6 for d in ds)
                            if key<ordered:return
                            if key==ordered:equiv.append((p,m,ds[0]))
                    for rows in product(*(options(tuple(sorted(a.values())),v) for a,v in zip(adj,ks))):
                        if any(tuple(tuple(sorted(m*(r-off)%6 for r in rows[i])) for i in p)<rows for p,m,off in equiv):continue
                        g=[[-2]*6 for _ in ks]
                        for i,s in enumerate(rows):
                            for r in s:g[i][r]=-1
                            for j,d in adj[i].items():g[i][d]=j
                        # test full chords through arbitrarily many junctions
                        for i,s in enumerate(rows):
                            for d in s:
                                if g[i][d]!=-1:continue
                                t=(d+3)%6;j=i
                                for _ in ks:
                                    j=g[j][t]
                                    if j<0:break
                                if j!=-2:break
                            else:continue
                            break
                        else:
                            f=faces(g)
                            if f:yield g,*f
                    return
                i,j=es[k]
                for d in range(1 if k==0 else 4 if mirror else 6):
                    h=(d+3)%6
                    if d in adj[i].values() or h in adj[j].values():continue
                    adj[i][j]=d;adj[j][i]=h
                    yield from build(k+1,mirror and d%3==0)
                    del adj[i][j],adj[j][i]
            yield from build(0,True)

def all_patterns():
    for b,n in [(6,3),(6,4),(5,3),(5,4),(5,5),(4,4),(4,5),(4,6)]:
        yield from patterns(n,b)

if __name__=='__main__':
    import time,json
    with open('networks.jsonl','w') as fp:
        for b,n in [(6,3),(6,4),(5,3),(5,4),(5,5),(4,4),(4,5),(4,6)]:
            t=time.time();count=0
            for g,ext,inner in patterns(n,b):
                count+=1
                print(json.dumps([g,ext,inner],separators=(',',':')),file=fp)
            print(b,n,count,round(time.time()-t,3),flush=True)
