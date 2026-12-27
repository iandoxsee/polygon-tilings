"""Exact combinatorics, using independent 60-degree bases (one per lattice).

The 4-tuple (a,b,c,d) encodes a + b*exp(i*pi/3) + c*exp(i*pi/6) + d*i.
All decisions about tiles and flips are integral. Only rendering uses floats.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import sqrt

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

H = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
O = (0,0,0,0)
U = [p+(0,0) for p in H]
V = [(0,0)+p for p in H]
D = {d:2*i+k for k,plane in enumerate((U,V)) for i,d in enumerate(plane)}


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def mul(a,t):
    return tuple(x*t for x in a)


def xy(a):
    x,y,z,w = a
    return ((2*x+y+sqrt(3)*z)/2,(sqrt(3)*y+z+2*w)/2)


def l2(a):
    x,y = a
    return x*x+x*y+y*y


def graph(a):
    x,y = a
    return max(abs(x),abs(y),abs(x+y))


def sides(v):
    return zip(v,v[1:]+v[:1])


@lru_cache(None)
def directions(v):
    return tuple(D[sub(b,a)] for a,b in sides(v))


def canonical(*v):
    i = v.index(min(v))
    v = v[i:]+v[:i]
    if (D[sub(v[1],v[0])]-D[sub(v[2],v[1])])%12 < 6:
        v = v[:1]+v[:0:-1]
    validate(v)
    return v


@lru_cache(None)
def validate(t):
    ds = directions(t)
    assert len(t) in (3,4)
    turns = [(j-i)%12 for i,j in sides(ds)]
    assert all(0<k<6 for k in turns) and sum(turns)==12
    if len(t)==3:
        assert set(turns)=={4}
    else:
        assert set(turns)<={1,3,5} and (ds[2]-ds[0])%12==(ds[3]-ds[1])%12==6
    return True


def quad(a,b,d):
    return canonical(a,b,add(b,d),add(a,d))


@lru_cache(None)
def kind(t):
    ds = directions(t)
    if len(t)==3:
        return 'UV'[ds[0]%2]
    return 'S' if (ds[1]-ds[0])%12==3 else 'R'


@lru_cache(None)
def loc(t):
    assert len(t)==3
    i = (directions(t)[0]%2)*2
    return ((kind(t),tuple(sum(x[k] for x in t) for k in (i,i+1))),t[0][2-i:4-i])


def labels(patch):
    # Requires unique labels
    out = [loc(t) for t in patch if len(t)==3]
    assert len(dict(out))==len(out)
    return dict(out)


def boundary(patch):
    arcs = Counter()
    for t in patch:
        validate(t)
        arcs.update(sides(t))
    assert max(arcs.values())==1
    return frozenset((a,b) for a,b in arcs if not arcs[b,a])


def cycle(patch,convex=True):
    edges = boundary(patch)
    nxt = dict(edges)
    assert len(nxt)==len(edges)
    v = [min(nxt)]
    for _ in range(len(nxt)-1):
        v.append(nxt[v[-1]])
    assert nxt[v[-1]]==v[0] and len(set(v))==len(nxt)
    if convex:
        # Positive unit-edge boundary turning through exactly 360 degrees.
        turns = [(j-i)%12 for i,j in sides(directions(tuple(v)))]
        assert max(turns)<6 and sum(turns)==12
    return tuple(v)


@lru_cache(None)
def produce(t,d,before):
    used = set()
    fresh = {canonical(*(add(x,d) for x in t))}
    for x,y in sides(t):
        w = quad(x,y,d)
        if w in before:used.add(w)
        else:fresh.add(w)
    assert used==set(before)
    cut = frozenset(used|{t})
    put = frozenset(fresh)
    # Check each exchange as a local tiling identity.
    assert boundary(cut)==boundary(put)
    assert sorted([sorted(kind(z) for z in m if len(z)==4)
                   for m in (cut,put)])==[['R','R'],['S']]
    return cut,put


@lru_cache(None)
def quad_lookup(q):
    return tuple(((b,a),sub(c,b)) for (a,b),c in zip(sides(q),q[2:]+q[:2]))


@lru_cache(None)
def adj_moves(t,row):
    # Infer every projectile shift from the *actual incident quadrilaterals*.
    # A square supplies a forward flip, or two rhombi must have the same shift.
    groups = defaultdict(list)
    for item in row:
        if item is not None:
            q,d = item
            groups[d].append(q)
    moves = []
    for d,qs in groups.items():
        if (len(qs)==1 and kind(qs[0])=='S') or len(qs)==2:
            cut,put = produce(t,d,tuple(qs))
            moves.append((d,cut,put))
    return moves


def legal(state):
    adj = {edge:(q,d) for q in state if len(q)==4 for edge,d in quad_lookup(q)}
    for t in state:
        if len(t)!=3:continue
        for d,cut,put in adj_moves(t,tuple(adj.get(e) for e in sides(t))):
            yield t,d,cut,put


def move(state,t,d):
    matches = [(cut,put) for u,r,cut,put in legal(state) if t==u and d==r]
    assert len(matches)==1,(t,d)
    cut,put = matches[0]
    return (state-cut)|put


def by_label(state,key,d):
    [t] = [q for q in state if len(q)==3 and loc(q)[0]==key]
    return move(state,t,d)


def make12():
    # Source and two targets in the unit regular dodecagon.
    a,b,c = set(),set(),set()
    for i in range(6):
        j = (i+1)%6
        a.add(canonical(O,U[i],U[j]))
        a.add(quad(U[i],U[j],V[i]))
        a.add(canonical(U[j],add(U[j],V[i]),add(U[j],V[j])))
        b.add(canonical(O,V[i],V[j]))
        b.add(quad(V[i],V[j],U[j]))
        b.add(canonical(V[i],add(U[i],V[i]),add(U[j],V[i])))
        c.add(canonical(O,V[i],V[j]))
        c.add(quad(V[i],V[j],U[i]))
        c.add(quad(add(U[i],V[i]),add(U[j],V[i]),sub(V[j],V[i])))
        c.add(canonical(V[j],add(U[i],V[j]),add(U[j],V[j])))
    assert cycle(a)==cycle(b)==cycle(c)
    return tuple(map(frozenset,(a,b,c)))


def make9():
    def assemble(elev_u,elev_v,codes):
        pieces = []
        for family,start,heights in ((U,2,elev_u),(V,1,elev_v)):
            for i,x in enumerate(heights,start):
                pieces.append(canonical(x,add(x,family[i]),add(x,family[i+1])))
        for code in codes.split():
            i,j,k,l = map(int,code)
            u,v = U+[O],V+[O]
            pieces.append(quad(add(u[i],v[k]),add(u[j],v[k]),sub(v[l],v[k])))
        return frozenset(pieces)
    a = assemble([O]*3,[U[3],U[4]],'2312 6561 2361 4563 3462 6261 3423')
    b = assemble([V[3]]*3,[U[5]]*2,'6212 6512 6223 6523 2323')
    assert cycle(a)==cycle(b) and len(cycle(a))==9
    return a,b


def subdivide(t,m):
    o = mul(t[0],m)
    u,v = sub(t[1],t[0]),sub(t[-1],t[0])
    for i in range(m):
        for j in range(m-i if len(t)==3 else m):
            p = add(o,add(mul(u,i),mul(v,j)))
            r,s = add(p,u),add(p,v)
            if len(t)==4:
                yield quad(p,r,v)
            else:
                yield canonical(p,r,s)
                if i+j<m-1:yield canonical(r,s,add(r,v))


def scale(patch,m):
    return frozenset(tile for t in patch for tile in subdivide(t,m))


if __name__=='__main__':
    for family in (make9(),make12()):
        for patch in family:
            print(Counter(map(kind,patch)),len(list(legal(patch))),len(cycle(patch)))
