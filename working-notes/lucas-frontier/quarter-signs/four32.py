"""Exact sample audit for the auxiliary polynomial and four sign assignments."""
from math import gcd
from sympy import Poly, symbols, primerange, sqrt_mod, totient, divisors, ZZ


X=symbols('X')

def lucas_forms(n):
    # F_n(1,X^2) by exact polynomial division. Reverse to factor in P.
    U=[Poly(0,X),Poly(1,X)]
    for _ in range(2,n+1):
        U.append(U[-1]-U[-2]*Poly(X**2,X))
    F={}
    for j in divisors(n)[1:]:
        F[j]=U[j]
        for d in divisors(j)[1:-1]:
            F[j]=F[j].exquo(F[d])
    coeff,fs=F[n].factor_list()
    assert len(fs)==2 and all(e==1 for _,e in fs)
    a,b=[p*p.nth(0) for p,_ in fs]
    assert a*b==F[n] and a.nth(0)==b.nth(0)==1
    return a,b

def root(f,J):
    # S(4X) has integral coefficients.
    a=[1]
    for i in range(1,J):
        x=int(f.nth(i))*4**i-sum(a[j]*a[i-j] for j in range(1,i))
        assert x%2==0
        a.append(x//2)
    return a

def solve(mat):
    # Fraction-free row elimination with content removal.
    rows = [list(map(int,r)) for r in mat]
    pivots = []
    k = 0
    for col in range(len(rows[0])):
        if k==len(rows):
            break
        i = min((i for i in range(k,len(rows)) if rows[i][col]),
                key=lambda i:abs(rows[i][col]),default=None)
        if i is None:
            continue
        rows[i],rows[k] = rows[k],rows[i]
        pivots.append(col)
        x=rows[k][col]
        for j in range(k+1,len(rows)):
            if not rows[j][col]:
                continue
            y=rows[j][col]
            g=gcd(x,y)
            u,v=x//g,y//g
            sub=[u*a-v*b for a,b in zip(rows[j][col:],rows[k][col:])]
            h=gcd(*sub) or 1
            rows[j][col:]=[a//h for a in sub]
        k+=1
    vec=[0]*len(rows[0])
    vec[next(j for j in range(len(vec)) if j not in pivots)]=1
    for i in reversed(range(k)):
        c=pivots[i]
        p=-sum(a*b for a,b in zip(rows[i],vec))
        q=rows[i][c]
        t=gcd(p,q)
        vec=[a*(q//t) for a in vec]
        vec[c]=p//t
    return vec

def check(n):
    f,h=lucas_forms(n)
    d=f.degree()
    assert d==h.degree()==int(totient(n))//2 and d%2==0
    L,J=5*d,16*d
    degs=[L,L-d//2,L-d//2,L-d]
    A=[root(p,J) for p in [Poly(1,X),f,h,f*h]]
    mat=[[ZZ(r[i-j]*4**j if j<=i else 0) for r,l in zip(A,degs)
          for j in range(l+1)] for i in range(J)]
    # Solve in the even subspace since h(X)=f(-X). The test against
    # every original row below does not depend on the symmetry shortcut.
    assert f.compose(Poly(-X,X))==h
    sizes=[j+1 for j in degs]
    i,j,k,l=sizes
    cols=[[(t,1)] for t in range(0,i,2)]
    cols+=[[(i+t,1),(i+j+t,(-1)**t)] for t in range(j)]
    cols+=[[(i+j+k+t,1)] for t in range(0,l,2)]
    red=[[sum(row[c]*v for c,v in group) for group in cols] for row in mat[::2]]
    small=solve(red)
    vec=[0]*sum(sizes)
    for val,group in zip(small,cols):
        for c,v in group:
            vec[c]=val*v
    g=gcd(*vec)
    vec=[v//g for v in vec]
    assert max(map(abs,vec))<=32**(30*J)
    assert all(sum(x*y for x,y in zip(row,vec))==0 for row in mat)
    V=[]
    for l in degs:
        V.append(Poly.from_list(vec[l::-1],X))
        vec=vec[l+1:]
    a,b,c,z=V
    W=(a*a+b*b*f-h*(c*c+z*z*f))**2-4*f*(a*b-c*z*h)**2
    assert not W.is_zero and W.degree()<=4*L
    W=W.exquo(Poly(X**J,X))
    assert W.degree()<=4*d
    # A root in P^1(Q) would give a projective root in every reduction.
    while W.nth(0)==0:
        W=W.exquo(Poly(X,X))
    r=0
    for ell in primerange(3,500):
        if W.LC()%ell==0:
            continue
        coeff=[int(v%ell) for v in W.all_coeffs()]
        def evaluate(t):
            v=0
            for c in coeff:
                v=(v*t+c)%ell
            return v
        if all(evaluate(t) for t in range(ell)):
            r=ell
            break
    checks=0
    for p in [2,3,5,7]:
        t=8 if p==2 else p
        mod=p**J
        u=[int(sqrt_mod(int(F.eval(t)),mod*p)) for F in [f,h]]
        for xx in [u[0],-u[0]]:
            for yy in [u[1],-u[1]]:
                assert any((a.eval(t)+i*xx*b.eval(t)+j*yy*c.eval(t)
                            +i*j*xx*yy*z.eval(t))%mod==0
                           for i in [-1,1] for j in [-1,1])
                checks+=1
    print('degree',d,'order',J,'prime ruling out the exceptional list (0 if inconclusive)',r,'sign checks',checks,flush=True)
    return d,J,r,checks

if __name__=='__main__':
    runs=[check(n) for n in range(31,61,2) if int(totient(n))%4==0 and totient(n)<=24]
    assert runs
