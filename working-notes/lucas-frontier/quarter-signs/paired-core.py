"""Composite paired tests with possible shared valuation bits. See paired-core.md."""
from math import gcd
from pathlib import Path
from runpy import run_path
from sympy import cyclotomic_poly, symbols, factorint
helpers=run_path(str(Path(__file__).with_name("orbit-descent.py")))
add,elim,solve,insert=[helpers[f] for f in ("add","elim","solve","insert")]


def run(p,gen,k,c,*,full_odd_start=False):
    h=3
    assert (p,gen,k) in ((679,326,62),(903,209,130))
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
    G=[1,gen,fold(gen*gen)]
    assert len(set(G))==3 and fold(gen**3)==1
    tags=G+[fold(k*j) for j in G]
    assert len(set(tags))==6
    J=sorted({fold(g*pow(k,i,p)) for i in range(3) for g in G})
    assert len(J)==9 and fold(k**3)==1
    if full_odd_start:
        assert c is None
        J=[i for i in units if fold(i**(63 if p==903 else 9))==1]
        assert len(J)==(63 if p==903 else 9)
    q=max(fac);m=p//q
    reps=[j for j in range(1,m//2+1) if gcd(j,m)==1]
    assert q%m in (1,m-1)
    Q=[]
    for a in range(q):
        v=[2,a]
        for j in range(1,m):v.append((v[-1]*a-v[-2])%q)
        if v[m]==2 and len(set(v[:m//2+1]))==m//2+1:
            Q=v;break
    assert Q
    def resid(a,f):
        b=p//f
        if m==gcd(b,m):return sum(int(pow(a%q,q//2,q)==q-1)<<j for j in reps)
        def bit(i):
            x=(1+sum(Q[t*b*i%m] for t in range(1,(a+1)//2)))%q
            assert x
            return int(pow(x,q//2,q)==q-1)
        return sum(bit(i)<<i for i in reps)
    def project(x):return x^add(sigma(x,g) for g in G)
    def projectJ(x):return x^add(sigma(x,g) for g in J)
    def shift(w,g):return sum(((w>>fold(i*g))&1)<<i for i in units)
    def sp(w,T): return w^add(shift(w,g) for g in T)
    def r(j):return inv(1^norm(1<<j))^1
    tests=[]
    for f in range(3,p+1,2):
        if p%f:continue
        b=p//f
        for a in range(1,f,2):
            if gcd(a,f)!=1:continue
            digit=r(a*b)^r(b)
            sign=sum(((a*i//f-i//f)%2)<<i for i in units)
            tests.append((digit,sign,resid(a,f)))
    trmask=sum(1<<i for i in range(p) if gcd(i,p)==1)
    def digitals(z):
        y=mul(z,r(1))
        tr=sum(((y&(((trmask>>i)|(trmask<<(p-i)))&mask)).bit_count()%2)<<i for i in range(p))
        return sum(((tr&t).bit_count()%2)<<a for a,(t,_,_) in enumerate(tests))
    def signs(s,v=0):
        return sum((((s&t).bit_count()+(v&u).bit_count())%2)<<a for a,(_,t,u) in enumerate(tests))
    def vshift(v,g):
        return sum(((v>>min(i*g%m,-i*g%m))&1)<<i for i in reps)
    def vp(v,T):return v^add(vshift(v,g) for g in T)
    def vals(T):
        return {vp(z,T) for z in range(1<<(m//2+1)) if z & ~sum(1<<i for i in reps)==0}
    if c is None:
        vs=vals(J)
        a=rank(sp(s,G) for _,s,_ in tests)
        print(p,"signature rank",a,"of",d-d//h,"initial valuation patterns",len(vs),flush=True)
        assert all(digitals(z)==signs(s) for z,s,_ in tests)
        V={signs(0,v) for v in vs}
        assert len(V)==len(vs)
        cuts=[sp(sum(1<<j for j in units[:i]),J) for i in range(d+1)]
        initial=projectJ(sq(eta(1)))
        l=digitals(initial)
        assert all(l^signs(s) not in V for s in cuts)
        for v in (0,1,-1):
            u=sp(sum(((3*i>p if v==1 else 6*i<p if v==-1 else 0))<<i for i in units),J)
            bad=[i for i,s in enumerate(cuts) if s!=u and signs(s^u) in V]
            assert not bad,(v,bad)
        print("All projected prefix screens passed",len(cuts),flush=True)
        if full_odd_start:return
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
    # At 679 the two representatives have equal parities at 97.
    # At 903 the projected parities vanish at 43, and the six roots
    # are separated at the only moved prime 3.
    assert (p==679 and k%m in (1,m-1)) or (p==903 and
        len({min(i%301,-i%301) for i in tags})==6)
    vv=vals(G)
    for v in vv:insert(piv,signs(0,v)^(signs(0,v)<<width),0)
    need=2*(d-d//h)+len(vv).bit_length()-1
    assert len(piv)==need,("ambiguity",len(piv),need)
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
    if deep!='trace':
        assert elim(torsion,deep)[0]
        deep='nonzero'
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
                shallow='nonzero'
    return len(piv),len(torsion),len(branch),deep,shallow

def rank(vectors):
    m={}
    for v in vectors:
        insert(m,v,0)
    return len(m)




if __name__=='__main__':
    assert __debug__
    for p,g,k in [(679,326,62),(903,209,130)]:
        for c in (None,2,-2,1,-1):
            print(p,g,k,c,*run(p,g,k,c),flush=True)
    screen=run_path(str(Path(__file__).with_name("inertia-primes.py")))['screen']
    for l in (6791,14939,19013):
        screen(679,3,l)
        print('679 auxiliary prime',l)
