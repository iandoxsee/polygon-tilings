"""Global ambiguity demonstration for K=Q(zeta_201)^+.
The local formulas and elimination routines are from closed-orbit.py.
No assertion of independence of those routines. Standard Python + SymPy.
"""
from math import gcd
from pathlib import Path
from runpy import run_path
from sympy import cyclotomic_poly, symbols, factorint
helpers=run_path(str(Path(__file__).with_name("orbit-descent.py")))
add,elim,solve,insert=[helpers[f] for f in ("add","elim","solve","insert")]


def run(p,h,k,c):
    assert (p,h,k)==(201,3,2)
    fac=factorint(p)
    assert p%2 and p>15 and max(fac.values())==1
    assert gcd(k,p)==1
    units=[i for i in range(1,p//2+1) if gcd(i,p)==1]
    d=len(units)
    assert d%h==0 and h%2 and h>1
    mask=(1<<p)-1
    def fold(i):return min(i%p,(-i)%p)
    def eta(i):return norm((1<<(i%p))^(1<<(-i%p)))
    X=symbols("X")
    mod=sum((int(a)%2)<<i for i,a in enumerate(reversed(cyclotomic_poly(p,X,polys=True).all_coeffs())))
    def norm(a):
        while a>>(2*d):
            a^=mod<<(a.bit_length()-2*d-1)
        return a
    def mul(a,b):
        c=0
        while a:
            t=a & -a
            c ^= b << (t.bit_length()-1)
            a ^= t
        return norm((c & mask) ^ (c>>p))
    def sq(a): return mul(a,a)
    def inv(a):
        b,w,v=mod,1,0
        while a!=1:
            if not a:raise ZeroDivisionError
            if a.bit_length()<b.bit_length():
                a,b,w,v=b,a,v,w
            s=a.bit_length()-b.bit_length()
            a ^= b<<s
            w ^= v<<s
        return norm(w)
    def div(a,b):return mul(a,inv(b))
    def sigma(a,j):
        v=0
        while a:
            t=a&-a
            v^=1<<((t.bit_length()-1)*j%p)
            a^=t
        return norm(v)
    order=next(j for j in range(1,d+1) if fold(pow(2,j,p))==1)
    assert order%h==0
    G=[fold(pow(2,j*order//h,p)) for j in range(h)]
    tags=G+[fold(k*j) for j in G]
    assert order==33 and len({min(i%67,-i%67) for i in tags})==2*h
    assert {g%67 for g in G} - {pow(3,j,67)*b %67 for j in range(11) for b in (-1,1)}
    assert len(set(tags))==2*h
    length=next(i for i in range(1,d+1) if fold(pow(k,i,p))==1)
    J=sorted({fold(g*pow(k,i,p)) for i in range(length) for g in G})
    assert len(J)%2
    def project(x):return x^add(sigma(x,g) for g in G)
    def projectJ(x):return x^add(sigma(x,g) for g in J)
    def shift(w,g):return sum(((w>>fold(i*g))&1)<<i for i in units)
    def sp(w,T): return w^add(shift(w,g) for g in T)
    def r(j):return inv(1^norm(1<<j))^1
    def seed_rank(T):
        digit=r(1)^add(r(g*g%p) for g in T)
        return rank(sigma(digit,g) for g in units)
    tests=[]
    for f in (p,p//3):
        b=p//f
        for a in range(1,f,2):
            if gcd(a,f)!=1:continue
            digit=r(a*b)^r(b)
            sign=sum(((a*i//f-i//f)%2)<<i for i in units)
            tests.append((digit,sign))
    trmask=sum(1<<i for i in range(p) if gcd(i,p)==1)
    def digitals(z):
        y=mul(z,r(1))
        return sum(((mul(y,t)&trmask).bit_count()%2)<<a for a,(t,_) in enumerate(tests))
    def signs(s):
        return sum(((s&t).bit_count()%2)<<a for a,(_,t) in enumerate(tests))
    if c is None:
        assert len(J)==33 and len(G)==3
        print("J and H seed ranks vs targets", seed_rank(J),d-d//len(J),seed_rank(G),d-d//len(G))
        assert seed_rank(G)<d-d//len(G)
        print("H projected unit-sign rank",rank(sp(s,G) for _,s in tests))
        assert rank(sp(s,G) for _,s in tests)==42
        assert all(digitals(z)==signs(s) for z,s in tests)
        cuts=[sp(sum(1<<j for j in units[:i]),J) for i in range(d+1)]
        initial=projectJ(sq(eta(1)))
        assert all(digitals(initial)!=signs(s) for s in cuts)
        for v in (0,1,-1):
            u=sp(sum(((3*i>p if v==1 else 6*i<p if v==-1 else 0))<<i for i in units),J)
            bad=[i for i,s in enumerate(cuts) if s!=u and signs(s^u)==0]
            assert not bad,(v,bad)
        print("All projected prefix screens passed",len(cuts))
    def artin(invariant):
        system={};ker={}
        for i in units:
            x=eta(i)
            if invariant:x^=project(x)
            a,v=elim(system,x^sq(x),x)
            if a:system[a.bit_length()]=a,v
            else:insert(ker,v,0)
        return system,[v for v,_ in ker.values()]
    AS,bits=artin(False)
    AS0,places=artin(True)
    assert len(bits)==d//order and len(AS)+len(bits)==d
    assert len(AS0)+len(places)==d//h
    A=[];D=[]
    for i in tags:
        a=eta(i);da=1
        if c is not None:
            da^=(c*(c+1)//2)%2
            if c%2:da^=a
            a=inv(a^(c%2))
            da=mul(da,sq(sq(a)))
        A.append(a);D.append(da)
    S=add(A)
    E=[1,0,0,0,0]
    for a in A:
        for j in range(4,0,-1):E[j]^=mul(a,E[j-1])
    def sym(i,j):
        z=1
        for t in range(1,j+1):z=E[t]^mul(z,A[i])
        return z
    def oriented(i,j):
        if i==j:return 0
        a=A[i]^A[j]
        return div(D[i]^D[j]^mul(A[j],a),sq(a))
    rows={i:[oriented(i,j) for j in range(2*h)] for i in (0,h)}
    pairs=[]
    for j in units:
        def key(i):
            t=fold(j*tags[i])
            if c is None:return -t
            return (int({2:False,1:6*t<p,-1:3*t<p,-2:True}[c]),t)
        ids=sorted(range(2*h),key=key)
        pairs.extend((j,u,v) for u,v in zip(ids[::2],ids[1::2]))
    def mismatches(x,y):
        sigs=[shift(z,g) for z in (x,y) for g in G]
        return sum((((sigs[u]^sigs[v])>>j)&1)<<l for l,(j,u,v) in enumerate(pairs))
    width=len(tests)
    piv={}
    for x in units:
        z=sp(1<<x,G)
        for s,t in ((z,0),(0,z)):
            insert(piv, signs(s)^(signs(t)<<width)^(mismatches(s,t)<<(2*width)),0)
    assert len(piv)==2*(d-d//h),("ambiguity",len(piv),2*(d-d//h))
    def mismatch(x,y):
        C=[sigma(z,g) for z in (x,y) for g in G]
        def Z(i):
            return project(C[i]^add(mul(l,sq(C[i]^t)) for l,t in zip(rows[i],C)))
        return reduce_all(digitals(Z(0))^(digitals(Z(h))<<width))
    def reduce_all(a):
        for i in sorted(piv,reverse=True):
            if (a>>(i-1))&1:a^=piv[i][0]
        return a
    torsion={}
    for w in bits:
        x=project(w)
        insert(torsion,mismatch(x,0),0)
        insert(torsion,mismatch(0,x),0)
    assert len(torsion)==2*(len(bits)-len(places))
    branch=torsion.copy()
    for w in places:insert(branch,mismatch(0,w),0)
    assert not mismatch(0,1) and len(branch)==2*len(bits)-len(places)-1
    def test(u,second=False):
        C=[]
        for i in (0,h):
            v=mul(sq(u),sym(i,2))
            if second:v^=sym(i,4)
            a,z=elim(AS,project(v))
            if a:return 'trace'
            C.append(project(z))
        z=mismatch(*C)
        return z
    deep=test(1)
    if deep!='trace' and not elim(torsion,deep)[0]:
        assert S==1
        rho=sigma(E[2]^add(D),(p+1)//2)
        assert sq(rho)==E[2]^add(D)
        deep=test(rho,True)
        assert deep=='trace' or elim(torsion,deep)[0]
        deep='second/'+str(deep if deep=='trace' else deep.bit_count())
    elif deep!='trace':deep=deep.bit_count()
    shallow='-'
    if c not in (-2,2):
        a,z=elim(AS0,S)
        if a:shallow='AS'
        else:
            si=1
            for _ in range(order-1):si=sq(mul(S,si))
            u=mul(z,si)^1^mul(S,si)
            assert mul(S,sq(u))^u==1
            shallow=test(u)
            if shallow!='trace':
                assert elim(branch,shallow)[0]
                shallow=shallow.bit_count()
    return len(piv),len(torsion),len(branch),deep,shallow

def rank(vectors):
    m={}
    for v in vectors:
        insert(m,v,0)
    return len(m)


def audit_field(q):
    """Full real signatures at q and projected local norms in K/K_q."""
    from sympy import isprime
    assert isprime(q) and q>3
    d=q//2
    sig=rank(sum(((a*i//q)%2)<<(i-1) for i in range(1,d+1))
             for a in range(1,2*q,2) if a!=q)
    assert sig==d
    order=next(i for i in range(1,q) if pow(3,i,q) in (1,q-1))
    s=d//order
    m=d
    while m%2==0:m//=2
    expected=s-s*gcd(order,m)//m
    assert s*gcd(order,m)%m==0
    X=symbols("X")
    cyclo=cyclotomic_poly(q,X,polys=True).set_modulus(3)
    from sympy import Poly
    def algebra(exp):
        return Poly(sum(X**(x%q) for x in exp),X,modulus=3).rem(cyclo)
    group=[i for i in range(1,d+1) if pow(i,2*m,q)==1]
    assert len(group)==m
    t=[]
    for a in range(3,q,2):
        v=Poly(1,X,modulus=3)
        for j in range(order):
            v=(v*algebra(i*pow(3,j,q) for i in range(-(a//2),a//2+1))).rem(cyclo)
        assert (v*v).rem(cyclo).is_one
        # Obtain the norm's conjugates by permuting the exponents.
        # Rank of +/-1 vectors uses their multiplicative group law.
        w=Poly(1,X,modulus=3)
        for g in group:
            if g==1:continue
            f=Poly(sum(int(val)*X**((i*g)%q) for (i,),val in v.terms()),X,modulus=3)
            w=(w*f).rem(cyclo)
        if w.is_one:continue
        assert sorted([cyclo.gcd(w-1).degree(),cyclo.gcd(w+1).degree()])==[22,44]
        test=w-Poly(1,X,modulus=3)
        t.append((a,test))
        if s==3:break
    assert s==3 and expected==2 and t and t[0][0]==7
    assert m==33 and order==11
    print(q,'sigs',sig,'primes',s,'target',expected,'nontrivial',[a for a,_ in t])

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    audit_field(67)
    print("Center, sign/reciprocity rank, torsion rank, branch rank, deep and shallow quotient weights")
    for c in (None,1,-1,2,-2):
        print(c,*run(201,3,2,c))
