"""Two orbits, using binary symmetric polynomials."""
from random import Random
from functools import reduce
from operator import xor
from sympy import isprime
def add(L):return reduce(xor,L,0)
def elim(piv,a,b=0):
    while a and a.bit_length() in piv:
        u,v=piv[a.bit_length()]
        a^=u;b^=v
    return a,b
def solve(piv,a):
    a,b=elim(piv,a)
    assert not a
    return b
def insert(piv,a,b):
    a,b=elim(piv,a,b)
    if a:piv[a.bit_length()]=a,b
    else:assert not b

def run(p,h,k,c,seed=41):
    assert isprime(p) and (p//2)%h==0 and h%2 and h>1
    d = p//2
    mask = (1<<p)-1
    def fold(i): return min(i%p, (-i)%p)
    def eta(i): return norm((1 << (i%p)) ^ (1 << (-i%p)))
    def norm(a): return a ^ (mask if a >> (p-1) else 0)
    def mul(a,b):
        c=0
        while a:
            t=a & -a
            c ^= b << (t.bit_length()-1)
            a ^= t
        return norm((c & mask) ^ (c>>p))
    def sq(a): return mul(a,a)
    def inv(a):
        b,w,v=mask,1,0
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
    assert len(set(tags))==2*h
    def project(x):return x^add(sigma(x,g) for g in G)
    def shift(w,g):return sum(((w>>(fold(i*g)-1))&1)<<(i-1) for i in range(1,d+1))
    piv={}
    for j in range(2,d+1):
        digit=mul(eta(1),inv(eta(j)^eta(1)))^1
        sig=sum((fold(j*i)>i)<<(i-1) for i in range(1,d+1))
        insert(piv,project(digit),sig^add(shift(sig,g) for g in G))
    assert len(piv)==d-d//h,(p,len(piv))
    if c is None:
        assert pow(k,2*h,p)!=1
        if p in (277,349):
            assert pow(k,(p-1)//3,p)==1
        else:
            H={163:27,397:33,491:35,937:39}[p]
            J=[j for j in range(1,d+1) if pow(j,2*H,p)==1]
            assert len(J)==H and k in J and all(i in J for i in G)
            R={}
            for j in range(2,d+1):
                b=mul(eta(1),inv(eta(j)^eta(1)))^1
                insert(R,b^add(sigma(b,g) for g in J),0)
            assert len(R)==d-d//H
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
    n=order//h
    si=1
    for _ in range(n-1):si=sq(mul(S,si))
    si=mul(S,sq(si))
    zero=1^mul(S,si)
    assert mul(S,zero)==0
    def violation(xy):
        x,y=xy&mask,xy>>p
        ss=[shift(solve(piv,x),g) for g in G]+[shift(solve(piv,y),g) for g in G]
        for j in range(1,d+1):
            def key(i):
                t=fold(j*tags[i])
                if c is None:return -t
                return (int({2:False,1:6*t<p,-1:3*t<p,-2:True}[c]),t)
            ids=sorted(range(2*h),key=key)
            for u,v in zip(ids[::2],ids[1::2]):
                if ((ss[u]^ss[v])>>(j-1))&1:return j,u,v
        return False
    rng=Random(seed)
    T={}
    goal=(h-1)*d//h
    def packed(L):return sum(a<<(i*p) for i,a in enumerate(L))
    ref=None
    for trial in range(8*goal+100):
        x=add(eta(i+1) for i in range(d) if rng.getrandbits(1))
        if order//h>=10:x^=project(x)
        try:
            E=[inv(x^a) for a in A]
            s=inv(add(E))
        except ZeroDivisionError:continue
        f=reduce(mul,(x^a for a in A))
        z=mul(sq(s),inv(f))
        for _ in range((order//h if order//h>=10 else order)-1): z=sq(z)
        assert sq(z)==mul(sq(s),inv(f))
        V=[z]
        for _ in range(h-2):V.append(mul(V[-1],x))

        coeff=[sq(e) for e in E]
        const=[mul(da^mul(a,x^a),b) for a,da,b in zip(A,D,coeff)]
        dx=mul(sq(s),add(const))
        L=[u^mul(dx,w) for u,w in zip(const,coeff)]
        assert not add(L)
        l=add(L[:h])
        # Trace a point over K to the subfield when the residue fields there are small.
        if order//h<10:
            V=[v^project(v) for v in V]
            L=[sigma(z,g) for z in [add(sigma(L[o+(-i)%h],G[i]) for i in range(h)) for o in (0,h)] for g in G]
            l=add(L[:h])
        assert [sigma(L[0],g) for g in G]==L[:h]
        assert [sigma(L[h],g) for g in G]==L[h:]
        tv,lv=packed(V),packed([L[0]^l,L[h]^l])
        if ref is None:ref,base=tv,lv
        insert(T,tv^ref,lv^base)
        if len(T)==goal:break
    assert len(T)==goal,(p,h,k,c,len(T),goal)
    Dhalf=base^solve(T,ref)
    def last(u):return solve(T,u<<((h-2)*p))
    def scale(w,x):return packed([mul(w,x&mask),mul(w,x>>p)])
    assert scale(zero^1,Dhalf)==last(si)
    AS={};ker={}
    for j in range(1,d+1):
        a=eta(j);a^=project(a)
        u,v=elim(AS,sq(a)^a,a)
        if u:AS[u.bit_length()]=u,v
        else:insert(ker,v,0)
    choices=[0]
    for e,_ in ker.values():choices+=[v^e for v in choices]
    assert len(choices)==2**(d//order)
    assert all(violation(scale(w,Dhalf))==False if w in (0,1) else violation(scale(w,Dhalf)) for w in choices)
    deep=violation(last(1))
    if not deep:
        assert S==1
        dS=add(D)^add(mul(u,v) for i,u in enumerate(A) for v in A[:i])
        r=sigma(dS,(p+1)//2)
        assert sq(r)==dS
        deep=('second',violation(last(r)^solve(T,1<<((h-3)*p))))
        assert deep[1]
    if c in (2,-2):return deep,'-'
    rem,b=elim(AS,S)
    if rem:return deep,'AS'
    first=last(mul(si,b)^zero)
    shallow=[violation(first^scale(w,Dhalf)) for w in choices]
    assert all(shallow)
    return deep,shallow
if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    p,h,k=map(int,sys.argv[1:4])
    for c in ([int(z) for z in sys.argv[4:]] if len(sys.argv)>4 else (None,1,-1,2,-2)):
        a,b=run(p,h,k,c)
        print(p,h,k,c,a,b if isinstance(b,str) else (b[0],len(b)),flush=True)
