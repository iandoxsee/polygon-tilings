"""Rational elimination on all network systems that survive exact box pruning."""
import sympy as S
from six_networks import D
import json,multiprocessing
from collections import Counter
from itertools import combinations
from math import lcm
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def gap(p):
    return 3-sum((a[1]-b[1])%6 for a,b in zip(p[1:],p))
def setup(net):
    g,ex,inn=net
    z=S.symbols('z:'+str(2*len(g)))
    pt=list(zip(z[::2],z[1::2]))
    lines=[det(D[d],pt[i])-det(D[d],pt[j]) for i,r in enumerate(g) for d,j in enumerate(r) if j>i]
    M,_=S.linear_eq_to_matrix(lines,z)
    R,piv=M.rref()
    free=tuple(x for i,x in enumerate(z) if i not in piv)
    assert len(piv)==len(lines) and len(free)<=5
    replace={z[c]:z[c]-sum(a*x for a,x in zip(R.row(i),z)) for i,c in enumerate(piv)}
    P=[tuple(x.subs(replace) for x in p) for p in pt]
    delta={};f={}
    for k,p in enumerate(ex):
        i,d=p[-1]
        h=det(D[d],P[i]).expand()
        delta[i,d]=h
        f[i,d]=(h*(det(P[i],D[(d+1)%6])-2)).expand()
    def area(p):
        return sum(det(P[i],P[j]) for (i,_),(j,_) in zip(p,p[1:]))
    base=[]
    for p in ex:
        i,d=p[0]
        base.append((gap(p)-1+area(p)+f[tuple(p[-1])]-f[i,(d+3)%6]).expand())
    for p in inn:
        base.append((area(p+p[:1])-1).expand())
    assert sum(base).expand()==0
    return free,P,delta,base
def equations(net,prepared,mask):
    g,ex,inn=net
    free,P,delta,base=prepared
    sq={t:(h*h).expand() if mask>>j&1 else S.Integer(0) for j,(t,h) in enumerate(delta.items())}
    eq=list(base)
    for k,p in enumerate(ex):
        i,d=p[0]
        eq[k]+=sq[tuple(p[-1])]-sq[i,(d+3)%6]
    assert sum(eq).expand()==0
    return eq[1:]
def rational_solutions(eq,vs):
    # At any common zero, evaluation on the standard monomials is a nonzero
    # left eigenvector of multiplication by each variable.
    from sympy.polys.fglmtools import _basis
    from sympy.polys.rings import ring
    from sympy.polys.groebnertools import groebner
    from sympy.polys.matrices import DomainMatrix
    from itertools import product
    R,*xx=ring(vs,S.QQ,order='grevlex')
    G=groebner([R.from_expr(f) for f in eq],R,method='f5b')
    if G==[R.one]:return
    if not all(any(lm[i] and sum(lm)==lm[i] for lm in (g.LM for g in G)) for i in range(len(vs))):
        raise ValueError('positive dimension')
    basis=_basis(G,R)
    candidates=[]
    for i,x in enumerate(xx):
        rows=[]
        for m in basis:
            rem=(x*R.term_new(m,S.QQ.one)).rem(G)
            assert rem.keys() <= set(basis)
            rows.append([rem.get(q,S.QQ.zero) for q in basis])
        cp=DomainMatrix.from_list(rows,S.QQ).charpoly()
        uni=S.Poly.from_list(cp,gens=vs[i],domain=S.QQ)
        values=[v for v in uni.ground_roots() if -1<v<1]
        if not values:return
        candidates.append(values)
    for pt in product(*candidates):
        s=dict(zip(vs,pt))
        if all(f.subs(s)==0 for f in eq):yield s

def ends(p,d):
    h=det(D[d],p)
    a=det(p,D[(d+1)%6])
    return tuple(v+(1-a-max(h,0))*w for v,w in zip(p,D[d])),h

def loop(poly):return zip(poly,poly[1:]+poly[:1])
def turn(a,b,c):return det(a,b)+det(b,c)+det(c,a)
def canonical(p):
    ans=[]
    for _ in range(6):
        for q in [p,[(y,x) for x,y in p]]:
            a,b=min(q)
            ans.append(tuple(sorted((x-a,y-b) for x,y in q)))
        p=[(-y,x+y) for x,y in p]
    return min(ans)

def check(net,P,mask):
    g,ex,inn=net
    if any(max(abs(x),abs(y),abs(x+y))>=1 for x,y in P):return
    for i,row in enumerate(g):
        for d,j in enumerate(row):
            if j<0:continue
            a,b=[v-u for u,v in zip(P[i],P[j])]
            assert det((a,b),D[d])==0
            if a*D[d][0]+b*D[d][1]<=0:return
    polys=[]
    for k,p in enumerate(ex):
        i,d=p[0];j,r=p[-1]
        s,hs=ends(P[i],(d+3)%6);t,ht=ends(P[j],r)
        if ht*(1 if mask>>k&1 else -1)<0:return
        if not 0<=gap(p)+hs-ht<6:return
        polys.append([s]+[P[a] for a,_ in p]+[t]+[D[(r+u)%6] for u in range(int(S.floor(ht))+1,int(S.ceiling(gap(p)+hs)))])
    for p in inn:polys.append([P[i] for i,d in p])
    for p in polys:
        assert sum(det(a,b) for a,b in loop(p))==1
        while True:
            for k,q in enumerate(p):
                if turn(p[k-1],q,p[(k+1)%len(p)])==0:
                    del p[k];break
            else:break
        for a,b in loop(p):
            if any(turn(a,b,c)<0 for c in p):return
    for p,q in combinations(polys,2):
        if not any(all(turn(a,b,c)<=0 for c in v) for u,v in [(p,q),(q,p)] for a,b in loop(u)):return
    n=lcm(*(int(S.Rational(x).q) for p in polys for v in p for x in v))
    return len(set(map(canonical,polys))),n,[[[int(n*a),int(n*b)] for a,b in p] for p in polys]
def task(job):
    index,net,masks=job
    prep=setup(net)
    vs,P,delta,base=prep
    counts=Counter();sols=[];fail=[]
    for k in range(1<<len(net[1])):
        if not masks>>k&1:continue
        eq=equations(net,prep,k)
        counts['branches']+=1
        try:
            for s in rational_solutions(eq,vs):
                assert all(f.subs(s)==0 for f in eq)
                v=check(net,[tuple(x.subs(s) for x in p) for p in P],k)
                if v and v not in sols:sols.append(v)
        except ValueError as err:fail.append([k,str(err)])
    assert not fail,(index,fail)
    return index,counts['branches'],sols

def jobs():
    with open('networks.jsonl') as a,open('six-bounds.txt') as b:
        for i,(net,line) in enumerate(zip(a,b,strict=True)):
            j,r,n,_,_,mask=map(int,line.split())
            net=json.loads(net)
            assert j==i and r==len(net[1]) and n==len(net[0])
            if mask:yield i,net,mask

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    with multiprocessing.Pool(4) as pool:
        for row in pool.imap(task,jobs()):
            print(json.dumps(row),flush=True)
