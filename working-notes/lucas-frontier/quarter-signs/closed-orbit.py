"""Closed two-orbit local test. The starting square ratios are a separate input.
No samples, tangent matrices or exhaustive mask loops. Use with assertions."""
from math import gcd
from pathlib import Path
from runpy import run_path
from sympy import cyclotomic_poly, symbols, factorint
helpers=run_path(str(Path(__file__).with_name("orbit-descent.py")))
add,elim,solve,insert=[helpers[f] for f in ("add","elim","solve","insert")]


def run(p,h,k,c,*,generator=None):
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
    if generator is not None:
        assert gcd(p,generator)==1 and fold(pow(generator,h,p))==1
        G=[fold(pow(generator,j,p)) for j in range(h)]
    elif order%h:
        assert len(fac)==1
        G=[j for j in units if pow(j,2*h,p)==1]
    else:G=[fold(pow(2,j*order//h,p)) for j in range(h)]
    tags=G+[fold(k*j) for j in G]
    assert len(set(tags))==2*h
    J=G
    jorder=h
    assert G[0]==1 and len(G)==h
    def project(x):return x^add(sigma(x,g) for g in G)
    def shift(w,g):return sum(((w>>fold(i*g))&1)<<i for i in units)
    piv={}
    # u_J is the product of the sine quotients over J.
    def r(j):return inv(1^norm(1<<j))^1
    lifted={j*j%p for j in J}
    assert len(lifted)==jorder
    digit=r(1)^add(r(j) for j in lifted)
    odd_lifts=[j if j%2 else p+j for j in lifted]
    sig=sum((sum(a*i//p for a in odd_lifts)%2)<<i for i in units)
    assert not add(sigma(digit,g) for g in J)
    assert add(shift(sig,g) for g in J)==0
    for j in units:
        insert(piv,sigma(digit,j),shift(sig,j))
    assert len(piv)==d-d//jorder,(p,len(piv))
    if generator is not None and c is None:
        # Also check the parity row when requested by the composite driver.
        y=solve(piv,project(sq(eta(1))))
        w=0
        for j in [0]+units:
            if j:w^=1<<j
            assert y!=w^add(shift(w,g) for g in G)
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
    def mismatch(x,y):
        C=[sigma(z,g) for z in (x,y) for g in G]
        def Z(i):
            return project(C[i]^add(mul(l,sq(C[i]^t)) for l,t in zip(rows[i],C)))
        sigs=[shift(z,g) for z in (solve(piv,Z(i)) for i in (0,h)) for g in G]
        return sum((((sigs[u]^sigs[v])>>j)&1)<<l for l,(j,u,v) in enumerate(pairs))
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
        assert z.bit_count()%h==0
        return z
    deep=test(1)
    if deep!='trace' and not elim(torsion,deep)[0]:
        # For S=0 the alternative global point needs the hypotheses
        # of genus-anchor.md. Restrict this path to its verified inputs.
        assert S==1 or (not S and c in (-2,2) and (p,h,k)==(827,59,2) and order==d)
        rho=sigma(E[2]^add(D),(p+1)//2)
        assert sq(rho)==E[2]^add(D)
        deep=test(rho,True)
        assert deep=='trace' or elim(torsion,deep)[0]
        deep='second/'+str(deep if deep=='trace' else deep.bit_count()//h)
    elif deep!='trace':deep=deep.bit_count()//h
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
                shallow=shallow.bit_count()//h
    return len(torsion),len(branch),deep,shallow

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    print('N h k center torsionRank branchRank deep shallow')
    for p,h,k in [(163,3,8),(277,23,2),(349,29,8),(397,11,27),(491,5,12),
                  (127,3,2),(241,5,2),(641,5,2),(57,3,2),(93,5,7),(111,3,7),
                  (143,3,3),(285,3,14),(429,3,16),(483,3,4),(555,3,16)]:
        for c in (None,1,-1,2,-2):
            print(p,h,k,c,*run(p,h,k,c),flush=True)
