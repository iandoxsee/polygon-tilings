"""Exact five-piece check for the regular lattice hexagon.
Python 3.10+ and SymPy 1.14.0. Run python five_hexagons.py [processes].
Run without -O. No size cutoff, floating point or external files.
See five-piece-argument.md for the geometric reduction.
"""
import sys
import multiprocessing
from itertools import combinations,product
import sympy as S
from collections import Counter
X,Y,A,B=S.symbols('X Y A B')
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def add(p,d,t):return tuple(x+t*y for x,y in zip(p,D[d]))
def opts(req,k=3):
    for s in combinations(range(6),k):
        if set(req)<=set(s) and all((s[i]-s[i-1])%6<=3 for i in range(k)):
            yield s
def rd(i,j):return (j-i)%6
def nextd(s,d):return s[(s.index(d)+1)%len(s)]
def trees():
    """Interior path with two or three vertices, up to rotations and reflection.
    Direction 0 is east, 1 is 60 degrees counterclockwise from east, etc.
    The two-vertex path is oriented toward its degree-four vertex.
    For three vertices the second edge goes in direction 0, 1 or 2.
    Opposite external rays give a full chord, as does a straight path
    extended at both ends. A face tuple consists of the first and last
    external ray, the lifted direction gap, and the signed determinant
    sum along the return path. Each ray is (vertex index, direction).
    """
    for l in [2,3]:
        for d in ([None] if l==2 else range(3)):
            pos=[(X,Y),add((X,Y),0,A)]
            if l==3:pos.append(add(pos[1],d,B))
            edges={(0,1):0}
            if l==3:edges[1,2]=d
            edges.update({(j,i):(k+3)%6 for (i,j),k in list(edges.items())})
            dirs={i:{v for (k,j),v in edges.items() if k==i} for i in range(l)}
            for sets in product(*(opts(dirs[i],4 if i==1 and l==2 else 3) for i in range(l))):
                if any((u+3)%6 in s and (u+3)%6 not in dirs[i] for i,s in enumerate(sets) for u in set(s)-dirs[i]):continue
                if l==2 or d==0:
                    if 3 in sets[0] and 0 in sets[-1]:continue
                faces=[]
                for i,s in enumerate(sets):
                    for r in set(s)-dirs[i]:
                        t=i; k=r; gap=0; area=0
                        while True:
                            v=nextd(sets[t],k);gap+=rd(k,v)
                            if v not in dirs[t]:break
                            j=next(j for (m,j),a in edges.items() if m==t and v==a)
                            gap-=3;area+=cross(pos[j],pos[t]);t=j;k=(v+3)%6
                        faces.append(((i,r),(t,v),gap,area))
                if min(f[2] for f in faces)<-1:continue
                yield ('tree',d,sets),pos,faces,[],(X,Y,A,B)[:l+1]
def rings():
    """An interior quadrilateral traversed counterclockwise.
    Its first two edge lengths A,B determine the other two by closure.
    A turn is one or two units of 60 degrees. Ignore configurations
    with an inner edge extended out to the boundary at both ends.
    """
    for turns in [(1,2,1,2),(1,1,2,2)]:
        ds=[sum(turns[:j]) for j in range(4)]
        pos=[(X,Y), (X+A,Y)]
        pos.append(add(pos[1],ds[1],B))
        z=(X-pos[2][0],Y-pos[2][1])
        a=cross(z,D[ds[3]])/cross(D[ds[2]],D[ds[3]])
        b=cross(D[ds[2]],z)/cross(D[ds[2]],D[ds[3]])
        pos.append(add(pos[2],ds[2],a))
        opp=[(ds[i-1]+3)%6 for i in range(4)]
        for rs in product(*[[(opp[i]+j)%6 for j in range(1,rd(opp[i],ds[i])) if max(j,rd(opp[i],ds[i])-j)<=3] for i in range(4)]):
            if any(rs[i]==(ds[i]+3)%6 and rs[(i+1)%4]==ds[i] for i in range(4)):continue
            faces=[]
            for i in range(4):
                j=(i+1)%4
                faces.append(((i,rs[i]),(j,rs[j]),rd(rs[i],ds[i])+rd(opp[j],rs[j])-3,cross(pos[j],pos[i])))
            yield ('ring',ds,rs),pos,faces,[a,b],(X,Y,A,B)
def systems(item):
    """Generate all branches for the signs of the external ray offsets."""
    name,pos,faces,extra,var=item
    delta={};base={}
    for key,_,_,_ in faces:
        i,d=key
        delta[key]=cross(D[d],pos[i])
        # P = a D + delta Dnext. L = 1-a-max(delta,0)
        base[key]=cross(pos[i],D[(d+1)%6])
    indep=list(dict.fromkeys(delta.values()))
    for signs in product([1,-1],repeat=len(indep)):
        sigma=dict(zip(indep,signs))
        flux={k:v*(base[k]-2+(v if sigma[v]>0 else 0)) for k,v in delta.items()}
        eq=[(5*(g+flux[i]-flux[j]+w)-6).expand() for i,j,g,w in faces]
        if len(faces)==5:
            assert sum(eq).expand()==0
            eq.pop()
        yield sigma,eq

def polygon_data(item, sol):
    _,pts,faces,_,_=item
    pts=[tuple(x.subs(sol) for x in p) for p in pts]
    def end(key):
        i,d=key
        h=cross(D[d],pts[i])
        return add(pts[i],d,1-cross(pts[i],D[(d+1)%6])-max(h,0)),h
    out=[]
    for (i,r),(j,t),gap,_ in faces:
        v,hi=end((i,r)); w,hj=end((j,t))
        assert 0<=gap+hj-hi<6
        chain=[pts[i],v]+[D[(r+u)%6] for u in range(int(S.floor(hi))+1,int(S.ceiling(gap+hj)))]+[w,pts[j]]
        if len(pts)<4 and abs(j-i)==2:chain.append(pts[1])
        assert sum(cross(p,q) for p,q in zip(chain,chain[1:]+chain[:1]))==S.Rational(6,5)
        while True:
            for k,p in enumerate(chain):
                u,v=chain[k-1],chain[(k+1)%len(chain)]
                if cross(u,p)+cross(p,v)+cross(v,u)==0:
                    del chain[k];break
            else: break
        out.append(chain)
    if len(pts)==4:out.append(pts)
    return out
def rh(p):
    lens=[max(abs(a-c),abs(b-d),abs(a+b-c-d)) for (a,b),(c,d) in zip(p,p[1:]+p[:1])]
    return sorted(lens)

def solve(fs,vs,sol):
    """A rational solution must hit a rational root of every nonzero
    univariate eliminant. Stop with an error if the branch is unresolved.
    """
    if any(f.is_number and f!=0 for f in fs):
        return
    if not vs:
        assert all(f==0 for f in fs)
        yield sol
        return
    u=vs[-1]
    polys=[f for f in fs if f.free_symbols=={u}]
    assert polys, (fs,vs,sol)
    poly=S.Poly(min(polys,key=lambda f:f.count_ops()),u,domain=S.QQ)
    for q in poly.ground_roots():
        if u in (A,B) and not 0<q<2: continue
        if u in (X,Y) and not -1<q<1: continue
        yield from solve([f.subs(u,q).expand() for f in fs],vs[:-1],sol|{u:q})

def verify(item):
    name,pos,faces,extra,var=item
    counts=Counter()
    found=set()
    for sigma,eq in systems(item):
        counts['branches']+=1
        G=S.groebner(eq,*var,order='lex',domain=S.QQ,method="f5b")
        assert G[0]==1 or G.is_zero_dimensional
        for sol in solve(list(G),var,{}):
            assert all(f.subs(sol)==0 for f in eq)
            if not all(-1<h.subs(sol)<1 for p in pos for h in [*p,sum(p)]):continue
            if not all(x.subs(sol)>0 for x in extra):continue
            if not all(v.subs(sol)*s>=0 for v,s in sigma.items()):continue
            pieces=polygon_data(item,sol)
            assert len(pieces)==5
            assert all(sum(cross(p,q) for p,q in zip(c,c[1:]+c[:1]))==S.Rational(6,5) for c in pieces)
            def repeated(c):
                if rh(c)!=[S.Rational(3,5)]*2+[1,1]:return False
                # Diagonals bisect each other, and all edges are lattice directions.
                return (all(c[0][j]+c[2][j]==c[1][j]+c[3][j] for j in range(2))
                    and all(any(cross((a-x,b-y),d)==0 for d in D)
                            for (a,b),(x,y) in zip(c,c[1:]+c[:1])))
            assert sum(repeated(c) for c in pieces)>=2,(name,sol,pieces)
            found.add(tuple(sol[u] for u in var))
    counts['survivors']=len(found)
    counts['patterns']=1
    return ('path' if name[0]=='tree' else 'cycle',len(pos)),counts,sorted(found)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    jobs=int(sys.argv[1]) if len(sys.argv)>1 else 4
    items=list(trees())+list(rings())
    print('SymPy',S.__version__,'patterns',len(items),flush=True)
    totals={}
    with multiprocessing.Pool(jobs) as pool:
        for item,(tag,counts,sol) in zip(items,pool.imap(verify,items)):
            totals.setdefault(tag,Counter()).update(counts)
            if sol: print(item[0],sol,flush=True)
    for tag,count in totals.items(): print(tag,count)
    print('Every surviving branch contains two congruent parallelograms.')
