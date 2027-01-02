"""Projected star test adapted from audit-split-orbit.py."""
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

def run(p,h,k,c):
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
    G=[j for j in range(1,d+1) if pow(j,2*h,p)==1]
    tags=G+[fold(k*j) for j in G]
    assert len(set(tags))==2*h
    def project(x):return x^add(sigma(x,g) for g in G)
    def shift(w,g):return sum(((w>>(fold(i*g)-1))&1)<<(i-1) for i in range(1,d+1))
    piv={}
    # Including -1, check the initial Lucas ratios at full digit rank.
    full={}
    insert(full,1,0)
    for j in range(2,d+1):
        digit=mul(eta(1),inv(eta(j)^eta(1)))^1
        sig=sum((fold(j*i)>i)<<(i-1) for i in range(1,d+1))
        insert(full,digit,0)
        insert(piv,project(digit),sig^add(shift(sig,g) for g in G))
    assert len(piv)==d-d//h,(p,len(piv))
    if p==397:
        J=[j for j in range(1,d+1) if pow(j,66,p)==1]
        assert len(J)==33 and k in J
        rel={}
        for x,_ in full.values():insert(rel,x^add(sigma(x,j) for j in J),0)
        assert len(rel)==d-d//33
    else:
        assert len(full)==d
    A=[];D=[]
    for i in tags:
        a=eta(i);da=1
        if c is not None:
            da^=(c*(c+1)//2)%2
            if c%2:da^=a
            a=inv(a^(c%2))
            da=mul(da,sq(sq(a)))
        A.append(a);D.append(da)
    from math import gcd
    def tr(x): return add(sigma(x,pow(2,j,p)) for j in range(order))
    m=d//order
    b=m*gcd(h,order)//h
    # Trace columns span the idempotents of the dyadic product.
    pivmask={}
    for j in range(1,d+1):insert(pivmask,tr(eta(j)),0)
    assert len(pivmask)==m
    def violation(x,y):
        ss=[shift(solve(piv,x),g) for g in G]+[shift(solve(piv,y),g) for g in G]
        res=0
        for j in range(1,d+1):
            def key(i):
                t=fold(j*tags[i])
                if c is None:return -t
                return (int({2:False,1:6*t<p,-1:3*t<p,-2:True}[c]),t)
            ids=sorted(range(2*h),key=key)
            for u,v in zip(ids[::2],ids[1::2]):
                res=(res<<1)^(((ss[u]^ss[v])>>(j-1))&1)
        return res
    # Digit of the oriented difference a_i-a_j.
    def L(i,j):
        diff=A[i]^A[j]
        return div(D[i]^D[j]^mul(A[j],diff),sq(diff))
    def sign(bits):
        def one(i):
            return project(add(mul(bits[j],L(j,i))^mul(bits[i],L(i,j)) for j in range(2*h) if j!=i))
        return violation(one(0),one(h))
    rank={}
    for z,_ in pivmask.values():
        for r,s in [(z,0),(0,z)]:
            bits=[sigma(u,g) for u in [r,s] for g in G]
            insert(rank,sign(bits),0)
    shallow=any(tr(a^A[0]) for a in A[:h])
    z=1^add(A)
    return len(rank)==2*m-b-1, shallow, [tr(mul(a^A[0],z)) for a in A[:h]], z
def test(p,h,c):
    d=p//2
    H=[j for j in range(1,d+1) if pow(j,2*h,p)==1]
    J=[j for j in range(1,d+1) if p!=397 or pow(j,66,p)==1]
    fold=lambda j:min(j%p,-j%p)
    reps=[j for j in J if j==min(fold(k*j) for k in H) and j!=1]
    span={}; good={}; tot={}; gs={}; n=0
    for j in reps:
        ok,sha,ts,z=run(p,h,j,c)
        insert(span,z,0)
        u=sum(v<<(p*i) for i,v in enumerate(ts))
        insert(tot,u,0)
        if ok:
            n+=1
            assert sha or c in (2,-2)
            insert(good,z,0)
            insert(gs,u,0)
    assert len(gs)>=len(tot)-len(span)+len(good)>0
    print(p,h,c,len(reps),n,len(span),len(good),len(tot),len(gs),flush=True)
if __name__=='__main__':
    assert __debug__
    for p,h in [(397,3),(127,3)]:
        for c in [None,1,-1,2,-2]:test(p,h,c)
