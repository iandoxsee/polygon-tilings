"""Standalone verifier, using SymPy polynomial arithmetic, no generator imports."""
from itertools import product
from pathlib import Path
import json,re
import sympy as s
from sympy.polys.matrices import DomainMatrix

x=s.Symbol('x')
def poly(z):return s.Poly(z,x,domain=s.ZZ)
def vec(a):return poly(sum(v*x**i for i,v in enumerate(a)))
def red(a,m):return a.set_modulus(m).set_domain(s.ZZ)
def inv(a,T,p):return a.set_modulus(p).invert(T.set_modulus(p)).set_domain(s.ZZ)
def rk(rows,p):
    return DomainMatrix.from_Matrix(s.Matrix(rows)).convert_to(s.GF(p)).rank()

def traces(d):
    a,b=poly(2),poly(x-2)
    ans=[]
    for _ in range(d):
        ans.append(b)
        a,b=b,poly(x-2)*b-a
    return ans

def upper(p,G,H,local):
    d=p//2
    eta=traces(d)
    # Recover the trace digit from the defining Frobenius, including at -1.
    def L(v):
        z=v.compose(poly((x-2)**2))-v*v
        w=z.exquo_ground(2)
        y=inv(v*v,G,2)
        return red((w*y).rem(G),2)
    def coords(a):
        return [int(a.nth(j))%2 for j in range(d)]
    def pairing(a,b):
        v=red((a*b).rem(G),2)
        # Tr(g) = coefficient of degree d-1 in g G' modulo G
        return int((v*G.diff()).rem(G).nth(d-1))%2
    units=[(L(poly(-1)),[1]*d)]
    v=poly(1)
    for i in range(1,d):
        v+=eta[i-1]
        units.append((L(v),[(j*(2*i+1)//p)%2 for j in range(1,d+1)]))
    assert rk([coords(l)+sign for l,sign in units],2)==d
    probes=[] if d%2 else [poly(1)]
    for co,digit in local:
        u=vec(co)
        assert u.LC()==1 and u.set_modulus(2).is_irreducible
        assert not red(H.rem(u),2).is_zero
        m=8 if red(H.diff().rem(u),2).is_zero else 4
        assert any(red((vec(y)**2-H).rem(u),m).is_zero
                   for y in product(range(m//2),repeat=u.degree()))
        if d%2:u=u*u.nth(0)
        l=L(u)
        assert red((l-sum((t for j,t in enumerate(eta) if digit>>j&1),poly(0))).rem(G),2).is_zero
        probes.append(l)
    assert all(not pairing(a,b) for a in probes for b in probes)
    assert rk([coords(a) for a in probes],2)==len(probes)==d//2
    tests=[]
    for l,sig in units:
        a=sig+[0]
        tests.append([a[i]^a[i+1] for i in range(0,d,2)]+[pairing(l,v) for v in probes])
    return d-rk(tests,2)-int(d%4==0)

def supports(p,H):
    if p==31:
        return [(poly(u),poly(y)) for u,y in [
            (x-1,1),(x**2-4*x+1,x),(x**2-3*x+1,x**2-4*x+2),
            (x**4-8*x**3+20*x**2-15*x-1,-x**2+3*x-1),
            (x**4-9*x**3+26*x**2-24*x+1,traces(7)[-1])]]
    return [(u,poly(1)) for u,_ in s.factor_list(H-1)[1]]+[(poly(x*x-7*x+11),poly(1312*x-3125))]

def relation(c,H,S,g):
    E,A,B,V,R,Y=c
    A,B,V,R,Y=map(vec,(A,B,V,R,Y))
    b=E[0]
    assert len(E)==len(S)+1 and min(E)>=0
    T=poly(1)
    for i,(u,v) in zip(E[1:],S):
        assert (H-v*v).rem(u).is_zero
        if i:assert red((V-v).rem(u),27).is_zero
        T*=u**i
    k=(T.degree()+g+b)//2
    assert 2*k==T.degree()+g+b and A.degree()<=k and B.degree()<=k-g-1
    assert R.degree()==g and R.LC()==1
    # Check the infinity condition on the chosen sheet as well as the norm.
    w=[1]
    for j in range(1,b):
        w.append(int(H.nth(2*g+2-j)-sum(w[i]*w[j-i] for i in range(1,j)))*14%27)
    for j in range(b):
        assert (A.nth(k-j)+sum(w[i]*B.nth(k-g-1-j+i) for i in range(j+1) if k-g-1-j+i>=0))%27==0
    norm=red(A*A-H*B*B,27)
    assert norm.LC()%3 and red(norm-T*R*norm.LC(),27).is_zero
    for u,v in [(T,V),(R,Y)]:
        assert red((v*v-H).rem(u),27).is_zero
        assert red((A+B*v).rem(u),27).is_zero
        inv(v,u,3)
    # Strip off the full T before recognizing the residual sheet, including
    # possible overlaps. B is invertible on R, hence no opposite-sheet zeros.
    inv(B,R,3)
    return R,Y

def midpoint(c,H,S,g):
    a,b,v=c
    R,Y=relation(a,H,S,g)
    U,Z=relation(b,H,S,g)
    assert red(R-U,3).is_zero and red(Y-Z,3).is_zero
    D=(R-U).exquo_ground(3)
    M=red((R+U)*5,9)
    T=M**3
    # inverse square root near the common sheet by Newton iteration
    W=inv(Y,M,3)
    for _ in range(4):
        W=red((W*(poly(3)-H*W*W)*5).rem(T),9)
    assert red((W*W*H-1).rem(T),9).is_zero
    # atanh around the midpoint instead of the one-sided logarithm
    L=red(((D*M*M+3*D**3)*W).rem(T),9)
    assert [int((poly(x**j)*L).rem(T).nth(3*g-1))%9 for j in range(g)]==v
    return v

def check(p,data):
    local,pairs=data
    d=p//2
    g=(d-1)//2
    G=sum(traces(d),poly(1))
    H=G*poly(x**(d%2))
    assert H.set_modulus(3).is_sqf and H.set_modulus(2).is_sqf
    S=supports(p,H)
    r=upper(p,G,H,local)
    assert r=={31:5,41:9}[p]
    L=[midpoint(pair,H,S,g) for pair in pairs]
    first=rk(L,3)
    if p==41:
        v=[sum(i*j for i,j in zip(row,[0,1,2,2,0,0,1,2]))%9 for row in zip(*L)]
        assert all(x%3==0 for x in v)
        L[-1]=[x//3 for x in v]
    A=[[x%3 for x in v] for v in L]+[[0]*(g-1)+[1]]
    assert rk(A,3)==len(A)
    lean=Path('Directions36.lean').read_text().split('def A'+str(p)+' :')[1].split('def B')[0]
    assert [list(map(int,a.split(','))) for a in re.findall(r'!\[([0-2,]+)\]',lean)]==A
    print('Verified p',p,'genus',g,'first rank',first,'after division',len(L),
          'with target',len(A),'rank bound',r)

if __name__=='__main__':
    for p,data in json.loads(Path('certificate36.json').read_text()).items():check(int(p),data)
