"""Test global sign rank on (1,2,c,4c) and on two fixed negative controls.
Binary arithmetic follows audit-minus-one.py. Standard Python with assertions enabled.
"""
from math import isqrt
from functools import cache


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def insert(piv,x,y):
    while x:
        k=x.bit_length()
        if k not in piv:
            piv[k]=x,y
            return
        a,b=piv[k]
        x^=a
        y^=b
    # Sign readout is used only if the square matrix has full rank.


def check(p):
    assert all(p%i for i in range(2,isqrt(p)+1))
    d=p//2
    I=range(1,d+1)
    allbits=(1<<d)-1
    one=(1<<p)-2
    def fold(i):
        return min(i%p,-i%p)
    def eta(i):
        return (1<<(i%p))^(1<<(-i%p))
    def mul(x,y):
        v=0
        for j in indices(y):
            v^=(x<<j & (one+1))^(x>>(p-j))
        return v^(one+1 if v&1 else 0)
    @cache
    def s(i):
        return sum(1<<(i*j%p) for j in range(1,p,2))


    masks=[]
    todo=set(I)
    while todo:
        a=min(todo)
        w=0
        while a in todo:
            todo.remove(a)
            w |= eta(a)
            a=fold(2*a)
        masks.append(w)
    f=d//len(masks)
    def trace(x):
        return sum(((x&w&((1<<(d+1))-1)).bit_count()%2)<<i for i,w in enumerate(masks))
    @cache
    def X(i):return s(i)^s(3*i)
    def L(i,j):return s(i+j)^s(i-j)
    basis={}
    insert(basis,one,allbits)
    for i in range(3,p,2):
        insert(basis,s(i)^s(1),sum(((i*j//p)%2)<<(j-1) for j in I))
    @cache
    def sign(x):
        v=0
        while x:
            u,w=basis[x.bit_length()]
            x^=u
            v^=w
        return v
    r=len(masks)
    assert r*f==d and all(mul(w,w)==w for w in masks)
    if len(basis)<d or r<2:return
    @cache
    def observe(w,j):
        return sign(mul(w,j))
    @cache
    def dot(i,j):
        return trace(mul(X(i),X(j)))
    def test(labels,h):
        a,b,c,e=labels
        A,B,C,E=map(X,labels)
        H=A^B^C^E
        if h==1:H^=mul(H,H)
        R=L(a,c)^L(b,e)^H
        T=L(a,e)^L(b,c)^H
        S=L(a,b)^L(c,e)^H
        cols=[(R^T,R^one),(R,R^S)]
        nr,nt,ns=sign(R),sign(T),sign(S)
        z=allbits^(nr|nt)
        rr=nr&ns
        t=nt&~ns
        assert (z|rr|t)==allbits
        assert z|rr|t==allbits
        # Recompute least roots independently, from the ordering of real traces.
        for i in I:
            j,k,l,m=[fold(i*q) for q in labels]
            u,v=(j-l)*(k-m),(j-m)*(k-l)
            if sum(6*q < (1 if h==1 else 2)*p for q in [j,k,l,m])%2:
                u,v=-u,-v
            least=min(0,u,v)
            assert (z if least==0 else rr if least==u else t)>>(i-1)&1
        piv={}
        for x,y in cols:
            def obs(w):
                s1,s2=observe(w,x),observe(w,y)
                return (z&s1)^(rr&s2)^(t&(s1^s2))
            assert obs(one)==0
            for w in masks[:-1]:insert(piv,obs(w),0)
        term=(dot(a,c)^dot(a,e)^dot(b,c)^dot(b,e),dot(c,a)^dot(c,e)^dot(b,a)^dot(b,e))
        local=all(mul(x,w) or mul(y,w) for x,y in [*cols,(T,one^S)] for w in masks)
        return bool(local),len(piv),bool(any(term))
    target=2*r-2
    for q,h in [((1,2,7,11),1)] if p==41 else ([((1,2,6,12),-1)] if p==127 else []):
        assert all(sum((w>>i)&1 for i in q)%2==0 for w in masks)
        local,rank,terminal=test(q,h)
        assert local and rank==target-1 and terminal
        print('control',p,q,h,local,rank,target,terminal,flush=True)
    total=passed=joint=0
    for j in I:
        labels=(1,2,j,fold(j*4))
        if len(set(labels))==4:
            for h in [-1,1]:
                local,rank,terminal=test(labels,h)
                assert local
                total+=1
                passed+=rank==target
                joint+=rank==target and terminal
    print(p,f,r,total,passed,joint,flush=True)
    return total,passed,joint

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    print('p f r tests full_sign_rank full_sign_rank_and_nonzero_terminal')
    results=[]
    for p in range(31,600,2):
        if all(p%i for i in range(2,isqrt(p)+1)):
            a=check(p)
            if a:results.append(a)
    print('primes',len(results),'totals',*map(sum,zip(*results)))
