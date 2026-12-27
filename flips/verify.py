"""Independent checks for the finite examples and the scaled shortest paths."""
from tiles import *
from collections import deque
from sys import argv


def short_label(k):
    plane,p = k
    return plane+str(next(i for i in range(6) if add(H[i],H[(i+1)%6])==p))


def table(a,b):
    seen = defaultdict(list)
    for t,d,cut,put in legal(a):
        k,_ = loc(t)
        r = next(t for t in put if len(t)==3)
        seen[k].append(loc(r)[1])
    goal = labels(b)
    for k,p in sorted(labels(a).items(),key=lambda r:short_label(r[0])):
        q = goal[k]
        before = sub(p,q)
        assert before!=(0,0)
        changes = []
        for r in sorted(seen[k]):
            after = sub(r,q)
            assert l2(after)>=l2(before)
            assert graph(after)>=graph(before)
            if len(goal)==5:assert l2(after)>l2(before)
            changes.append((r,l2(after),graph(after)))
        print(short_label(k),p,q,l2(before),graph(before),changes)


def bfs(a,targets):
    distance = {a:0}
    queue = deque([a])
    edges = 0
    while queue:
        state = queue.popleft()
        if any(state==t for t in targets): print('Reached target',targets.index(state)+1,'at distance',distance[state])
        for t,d,cut,put in legal(state):
            edges+=1
            nxt = (state-cut)|put
            if nxt not in distance:
                distance[nxt] = distance[state]+1
                queue.append(nxt)
    assert not edges%2
    print('Component with',len(distance),'states and',edges//2,'undirected edges')
    return len(distance),edges//2,[distance[t] for t in targets]


def proj(t,d):
    # 2*sqrt(3) times the projection, up to one common positive scale.
    # Each triangle lies entirely in the plane complementary to d.
    k,p = loc(t)[0]
    x,y = p
    if k=='U':
        _,_,a,b = d
        return a*(x+y)+b*y
    a,b,_,_ = d
    return a*x+b*(x+y)


def sharp(m):
    a,b,_ = make12()
    fine = scale(a,m)
    goal = labels(scale(b,m))
    assert sum(graph(sub(p,goal[k])) for k,p in labels(fine).items())==12*m**3
    count=0
    for i in range(12):
        k = ('U' if i<6 else 'V')+str(i%6)
        [t] = [t for t in a if len(t)==3 and short_label(loc(t)[0])==k]
        d = V[i] if i<6 else mul(U[(i+1)%6],-1)
        a = move(a,t,d)
        order = sorted(subdivide(t,m),key=lambda z:-proj(z,d))
        for row in range(m):
            for z in order:
                x = canonical(*(add(p,mul(d,row)) for p in z))
                fine = move(fine,x,d)
                count+=1
        assert scale(a,m)==fine
    assert a==b and count==12*m**3
    print('Scale',m,'tiles',len(fine),'shortest path',count)


if __name__=='__main__':
    print('Columns: label, elevation, target, squared Euclidean distance, graph distance, possible next triples (elevation, squared distance, graph distance)')
    u,v = make9()
    table(u,v)
    assert bfs(u,[v])==(87,176,[10])
    a,b,c = make12()
    table(a,c)
    if '--full' in argv:
        assert bfs(a,[b,c])==(57565,257004,[12,18])
    for m in (1,2,3,4):sharp(m)
