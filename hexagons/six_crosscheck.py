"""Alternate computation. Rebuild the external face equations by direct shoelace.
Uses the same networks and symbolic linear reduction as six_solve.
"""
import sympy as S
import six_solve as a
from six_networks import D
import json,multiprocessing
from sympy.polys.rings import ring
from sympy.polys.groebnertools import groebner
from sympy.polys.fglmtools import _basis
from itertools import product

def shoelace(net,prep,mask):
    g,ex,inn=net
    vs,P,delta,base=prep
    Q={};neg={}
    for k,((i,d),h) in enumerate(delta.items()):
        neg[i,d]=1-(mask>>k&1)
        e=(d+1-2*neg[i,d])%6
        w=h if mask>>k&1 else -h
        Q[i,d]=tuple((1-w)*x+w*y for x,y in zip(D[d],D[e]))
    def area(p):return sum(x*b-y*z for (x,y),(z,b) in zip(p,p[1:]+p[:1]))
    eq=[]
    for p in ex:
        i,d=p[0];j,r=p[-1]
        old=i,(d+3)%6;new=j,r
        side=r-neg[new]
        k=a.gap(p)+neg[new]-neg[old]
        if k<0:return None
        poly=[Q[old]]+[P[i] for i,d in p]+[Q[new]]+[D[(side+h)%6] for h in range(1,k+1)]
        eq.append((area(poly)-1).expand())
    for p in inn:eq.append((area([P[i] for i,d in p])-1).expand())
    assert sum(eq).expand()==0 and all((x-y).expand()==0 for x,y in zip(eq[1:],a.equations(net,prep,mask)))
    return eq[:-1]

def solve(eq,vs):
    # Reverse the variable order, switch the basis algorithm and factor charpolys.
    R,*xx=ring(vs,S.QQ,order='grevlex')
    G=groebner([R.from_expr(f) for f in eq],R,method='buchberger')
    if G==[R.one]:return
    assert all(any(g.LM[i] and sum(g.LM)==g.LM[i] for g in G) for i in range(len(vs)))
    B=_basis(G,R)
    roots=[]
    for x in xx:
        remainders=[(x*R.term_new(m,S.QQ.one)).rem(G) for m in B]
        M=S.Matrix([[r.get(m,0) for m in B] for r in remainders])
        fs=M.charpoly().factor_list()[1]
        qs=[-f.nth(0)/f.nth(1) for f,_ in fs if f.degree()==1]
        vals=[v for v in qs if -1<v<1]
        if not vals:return
        roots.append(vals)
    for point in product(*roots):
        s=dict(zip(vs,point))
        if all(f.subs(s)==0 for f in eq):yield s

def verify(job):
    i,net,mask=job
    prep=a.setup(net)
    vs,P,delta,base=prep
    found=[]
    for k in range(1<<len(net[1])):
        if not mask>>k&1:continue
        eq=shoelace(net,prep,k)
        assert eq is not None,(i,k)
        for s in solve(eq,vs[::-1]):
            v=a.check(net,[tuple(x.subs(s) for x in p) for p in P],k)
            if v and v not in found:found.append(v)
    return i,mask.bit_count(),found

if __name__=='__main__':
    with multiprocessing.Pool(4) as pool:
        for row in pool.imap(verify,a.jobs()):print(json.dumps(row),flush=True)
