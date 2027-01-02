"""Small polynomial certificates for global logarithm directions at 3."""
from infinity36 import curve, add, mul, trim, rank, divide
import sympy as sp
from random import Random
from functools import lru_cache
def mon(a,m):
    return [x*pow(a[-1],-1,m)%m for x in a]
def divm(A,U,m):
    if m==3:return divide(A,U)
    a=A.copy()
    b=[0]*max(0,len(a)-len(U)+1)
    inv=pow(U[-1],-1,m)
    while len(a)>=len(U):
        i=len(a)-len(U)
        q=b[i]=a[-1]*inv%m
        for j,v in enumerate(U):a[i+j]=(a[i+j]-q*v)%m
        trim(a)
    return b,a
def inverse(a,U,m):
    r,s=[x%3 for x in U],trim([x%3 for x in a])
    c,d=[],[1]
    while s:
        q,t=divide(r,s)
        r,s=s,t
        c,d=d,add(c,mul(d,q),3,-1)
    if len(r)!=1:raise ValueError
    c=mul(c,r)
    if m==3:return c
    t=3
    while t<m:
        c=divm(mul(c,add([2],mul(a,c,m),m,-1),m),U,m)[1]
        t*=t
    assert divm(mul(a,c,m),U,m)[1]==[1]
    return c
def factors(p):
    X=sp.Symbol('x')
    h=curve(p)
    return [list(map(int,reversed(f.all_coeffs()))) for f,_ in
            sp.factor_list(sp.Poly(sum(v*X**i for i,v in enumerate(h))-1,X))[1]]
def kernel(rows,n,m):
    # Unique projective kernel, normalizing a free variable to 1
    piv={}
    for r in rows:
        for j,q in piv.items():
            t=r[j]
            if t:r=[(x-t*y)%m for x,y in zip(r,q)]
        j=next((i for i,t in enumerate(r) if t%3),None)
        if j is None:raise ValueError
        u=pow(r[j],-1,m)
        piv[j]=[x*u%m for x in r]
    assert len(piv)==n-1
    w=[int(i not in piv) for i in range(n)]
    for j,r in reversed(piv.items()):w[j]=-sum(x*y for x,y in zip(w,r))%m
    return w

def infseries(H,n,m):
    r=[1]
    for i in range(1,n):
        r.append(((H[-1-i] if i<len(H) else 0)-sum(r[j]*r[i-j] for j in range(1,i)))*pow(2,-1,m)%m)
    return r
@lru_cache(None)
def setup(p):
    X=sp.Symbol('x')
    H=curve(p)
    h=sum(t*X**i for i,t in enumerate(H))
    if p==31:
        tr7=2*sp.chebyshevt(7,(X-2)/2)
        pairs=[(X-1,1),(X**2-4*X+1,X),(X**2-3*X+1,X**2-4*X+2),
               (X**4-8*X**3+20*X**2-15*X-1,-X**2+3*X-1),
               (X**4-9*X**3+26*X**2-24*X+1,tr7)]
    else:
        pairs=[(sum(t*X**i for i,t in enumerate(u)),1) for u in factors(p)]
        if p==41:pairs.append((X**2-7*X+11,-3125+1312*X))
    y=sp.Poly(0,X,modulus=3)
    z=sp.Poly(1,X,modulus=3)
    U=[]
    for u,v in pairs:
        assert not sp.rem(h-v*v,u,X)
        U.append(list(map(int,sp.Poly(u,X).all_coeffs()[::-1])))
        u=sp.Poly(u,X,modulus=3)
        v=sp.Poly(v,X,modulus=3)
        assert sp.gcd(u,v).degree()==0
        w=u.sqf_part()
        a,b,t=sp.gcdex(z,w)
        diff=(v-y).exquo(t)
        y+=z*((diff*a).rem(w.exquo(t)))
        z*=w.exquo(t)
        assert (y-v).rem(w).is_zero
    return H,U,[int(i)%3 for i in y.all_coeffs()[::-1]]
def residual(p,E,m,proof=False):
    H,U,start=setup(p)
    g=len(H)//2-1
    H=[x%m for x in H]
    T=[1]
    for e,f in zip(E[1:],U):
        for _ in range(e):T=mul(T,[x%m for x in f],m)
    n=len(T)-1
    b=E[0]
    assert (n+b+g)%2==0
    k=(n+b+g)//2
    assert k>=g+1 and b<=k
    v=divm(start,T,m)[1]
    for _ in range(10):
        if not divm(add(mul(v,v,m),H,m,-1),T,m)[1]: break
        z=divm(mul(H,inverse(v,T,m),m),T,m)[1]
        v=mul(add(v,z,m),[pow(2,-1,m)],m)
    else:raise ValueError
    # A+B*y pole bounded by k, zeros T plus b at the positive infinity
    cols=[]
    S=infseries(H,b,m)
    for poly,l in (([1],k),(v,k-g-1)):
        for i in range(l+1):
            w=divm([0]*i+poly,T,m)[1]
            W=([0]*(l-i)+([1] if l==k else S)+[0]*b)[:b]
            cols.append(w+[0]*(n-len(w))+W)
    z=kernel(list(zip(*cols)),len(cols),m)
    A,B=trim(z[:k+1]),trim(z[k+1:])
    R,rem=divm(add(mul(A,A,m),mul(H,mul(B,B,m),m),m,-1),T,m)
    assert not rem and not divm(add(A,mul(B,v,m),m),T,m)[1]
    if len(R)!=g+1 or not R[-1]%3:raise ValueError
    R=mon(R,m)
    Y=divm(mul(A,inverse(B,R,m),m),R,m)[1]
    Y=[-x%m for x in Y]
    inverse(Y,R,m)
    assert not divm(add(mul(Y,Y,m),H,m,-1),R,m)[1]
    if proof:return [E,A,B,v,R,Y]
    return R,Y
def witness(p,E,F):
    a,b=residual(p,E,9)
    u,v=residual(p,F,9)
    R=[x%3 for x in a]
    Y=trim([x%3 for x in b])
    assert R==[x%3 for x in u] and Y==trim([x%3 for x in v])
    diff=[(x-y)//3%3 for x,y in zip(a,u)]
    Z=divide(mul(diff,inverse(Y,R,3)),R)[1]
    out=[]
    for _ in R[1:]:
        out.append((Z+[0]*len(R))[len(R)-2])
        Z=divide([0]+Z,R)[1]
    return out
def find(p,steps,seed=36):
    H,U,start=setup(p)
    g=len(H)//2-1
    rand=Random(seed)
    found={}
    rows=[]
    print('p',p,U,flush=True)
    for i in range(steps):
        E=[rand.randrange(10)]+[rand.randrange(9 if len(u)==2 else 5 if len(u)==3 else 3) for u in U]
        E[0]+= (E[0]+g+sum((len(u)-1)*e for u,e in zip(U,E[1:])))%2
        if g+sum((len(u)-1)*e for u,e in zip(U,E[1:]))<max(E[0],2*g+2-E[0]):continue
        try:r,v=residual(p,E,3)
        except ValueError:continue
        key=tuple(r+v)
        if key in found:
            F=found[key]
            if E==F:continue
            z=witness(p,E,F)
            if rank(rows+[z])>len(rows):
                rows.append(z)
                print(E,F,z,'rank',len(rows),rank(rows+[[0]*(g-1)+[1]]),'step',i,flush=True)
                if len(rows)==g:break
        else:found[key]=E


def liftlog(p,E,F,m=9,rev=False):
    assert m in (9,27)
    # log(R_E/R_F)/3 through the cubic contribution
    if rev:E,F=F,E
    h=curve(p)
    a,b=residual(p,E,3*m)
    u,v=residual(p,F,3*m)
    diff=trim([(x-y)//3%m for x,y in zip(a,u)])
    R=[x%m for x in u]
    RR=mul(R,R,m)
    T=mul(RR,R,m)
    V=[x%m for x in v]
    for _ in range(2):
        V=mul(add(V,divm(mul(h,inverse(V,T,m),m),T,m)[1],m),[pow(2,-1,m)],m)
    assert not divm(add(mul(V,V,m),h,m,-1),T,m)[1]
    d2=mul(diff,diff,m)
    W=add(mul(diff,RR,m),mul(d2,R,m),m,-3*pow(2,-1,m))
    W=add(W,mul(d2,diff,m),m,3)
    w=divm(mul(W,inverse(V,T,m),m),T,m)[1]
    ans=[]
    for _ in R[1:]:
        ans.append((w+[0]*len(T))[len(T)-2])
        w=divm([0]+w,T,m)[1]
    assert [x%3 for x in ans]==witness(p,E,F)
    return ans

# Pairs of interpolation multiplicities chosen by the search above.
CASES={
31:[
    ([5, 0, 4, 4, 2, 1], [5, 0, 4, 2, 2, 2]),
    ([0, 3, 2, 3, 2, 0], [9, 8, 1, 4, 0, 1]),
    ([9, 8, 0, 3, 1, 1], [1, 8, 0, 0, 0, 0]),
    ([6, 1, 0, 4, 2, 0], [9, 8, 3, 0, 0, 2]),
    ([6, 1, 4, 3, 2, 0], [1, 6, 0, 4, 1, 2]),
],
41:[
    ([3, 6, 0, 8, 4, 4, 2, 1, 0, 1], [2, 1, 0, 4, 4, 4, 2, 1, 1, 3]),
    ([3, 0, 1, 1, 0, 0, 2, 2, 0, 0], [4, 2, 0, 2, 3, 3, 1, 1, 2, 0]),
    ([4, 8, 7, 5, 2, 3, 1, 1, 0, 2], [1, 7, 7, 6, 0, 1, 0, 2, 2, 3]),
    ([9, 6, 1, 3, 0, 2, 0, 0, 0, 4], [9, 1, 3, 2, 0, 0, 0, 0, 2, 4]),
    ([3, 2, 7, 6, 0, 2, 1, 1, 0, 1], [4, 5, 1, 3, 2, 4, 2, 0, 2, 0]),
    ([10, 7, 4, 2, 1, 1, 2, 2, 0, 4], [4, 6, 7, 5, 0, 0, 1, 1, 2, 2]),
    ([2, 8, 7, 4, 2, 0, 2, 2, 0, 3], [3, 5, 7, 2, 4, 0, 2, 0, 2, 3]),
    ([7, 0, 2, 0, 0, 2, 2, 0, 2, 0], [0, 0, 2, 1, 0, 0, 2, 2, 1, 0]),
],
}
