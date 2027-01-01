"""Closed-orbit equations compressed to a single adjacent real pair per curve."""
from math import isqrt
from functools import reduce
from operator import xor


def total(xs):
    return reduce(xor, xs, 0)


class System(dict):
    def reduce(self, a, b=0):
        while a.bit_length() in self:
            u, v = self[a.bit_length()]
            a ^= u
            b ^= v
        return a, b

    def put(self, a, b=0):
        u,v = self.reduce(a,b)
        if u:
            self[u.bit_length()] = u,v
        return v if not u else 0

    def solve(self,a):
        u,v=self.reduce(a)
        assert not u
        return v


def check(p,h,c,js):
    assert p > 3 and all(p%i for i in range(2,isqrt(p)+1))
    d=p//2
    G=range(1,d+1)
    H=[i for i in G if pow(i,2*h,p)==1]
    jsize=d//(d&-d)
    J=[i for i in G if pow(i,2*jsize,p)==1]
    assert len(H)==h and len(J)==jsize and h%2==1 and h>1 and set(H)<set(J)
    def fold(i):
        return min(i%p,(-i)%p)
    order=next(n for n in G if fold(pow(2,n,p))==1)
    assert order%h==0
    D={fold(pow(2,n,p)) for n in range(order)}
    b=d//order
    mask=(1<<p)-1
    one=mask-1
    def terms(x):
        while x:
            bit=x&-x
            yield bit.bit_length()-1
            x^=bit
    def eta(i):
        return (1<<i)|(1<<(p-i))
    def act(i,x):
        return total(1<<(i*j%p) for j in terms(x))
    def mul(x,y):
        z=total(y<<j for j in terms(x))
        w=(z&mask)^(z>>p)
        return w^mask if w&1 else w
    def sq(x):
        return act(2,x)
    def recip(x):
        # x^(2^order-2), including zero on the zero components.
        z=one
        for _ in range(order-1):
            z=sq(mul(z,x))
        assert mul(mul(x,z),x)==x
        return z
    def div(x,y):
        # Extended Euclidean algorithm with binary polynomials.
        a,b,u,v=y,mask,x,0
        while a!=1:
            assert a
            if a.bit_length()<b.bit_length():
                a,b,u,v=b,a,v,u
            shift=a.bit_length()-b.bit_length()
            a^=b<<shift
            u^=v<<shift
        while u.bit_length()>=p:
            u^=mask<<(u.bit_length()-p)
        u=u^mask if u&1 else u
        assert mul(u,y)==x
        return u
    def norm(x):
        return total(act(i,x) for i in H)
    def project(x):
        return x^norm(x)
    def invAS(x):
        assert project(x)==x
        # Invert 1+F on the augmentation summand for H, by odd cyclic averaging.
        n=order//h
        z=total(act(pow(2,j*n,p),x) for j in range(1,h,2))
        y=total(act(pow(2,i,p),z) for i in range(n))
        assert sq(y)^y==x and not norm(y)
        return y

    # The real sign column of (eta_j-eta_1)/(2-eta_1) is a strict comparison.
    L=System()
    assert not L.put(one,(1<<d)-1)
    for j in range(2,d+1):
        digit=div(eta(j),eta(j)^eta(1))
        signs=sum((fold(i*j)>i)<<(i-1) for i in G)
        assert not L.put(digit,signs)
    assert len(L)==d,(p,len(L))

    AS=System(); masks=System()
    for i in G:
        y=norm(eta(i))
        v=AS.put(sq(y)^y,y)
        if v:masks.put(v)
    basis=[a for a,_ in masks.values()]
    assert len(basis)==b and len(AS)+b==d//h
    assert all(sq(y)==y and norm(y)==y for y in basis)
    def root(i):
        a=eta(i)
        if c is None:return a,one
        u=div(one,a^(one if c%2 else 0))
        da=(one if (1+c*(c+1)//2)%2 else 0)^(a if c%2 else 0)
        return u,mul(da,sq(sq(u)))
    s=norm(root(1)[0])
    U=sorted({min(fold(i*j) for j in H) for i in J})
    if c in (1,-1):
        z0=AS.solve(s^total(act(i,s) for i in U))
    assert b==3 and basis==[total(eta(fold(i*j)) for j in D) for i in [7,5,1]]
    assert total(basis)==one
    assert len(U)==51 and fold(pow(2,42,p))==3
    # Check the shallow obstruction at infinity directly.
    if c is None:
        assert total(act(i,eta(1)^eta(js[0])) for i in D)
    if c in (-1,1):
        assert all(total(act(j,root(i)[0]^root(1)[0]) for j in D)==0 for i in J)
    print('p,h,c,b',p,h,c,b,'k choices',js,flush=True)
    rows={}
    for k in js:
        assert k in J and k not in D
        assert len({min(fold(pow(k,j,p)*u) for u in H) for j in range(51)})==51
        assert all(act(k,y) in basis and act(k,y)!=y for y in basis)
        tags=H+[fold(k*i) for i in H]
        A,delta=zip(*(root(i) for i in tags))
        S=total(A)
        assert S==s^act(k,s)
        def orderkey(i):
            t=tags[i]
            if c is None:return -t
            return (int(6*t<p if c==1 else 3*t<p if c==-1 else c==-2),t)
        sorted_ids=sorted(range(2*h),key=orderkey)
        pair=sorted_ids[:2]
        def diff(i,j):
            return div(delta[i]^delta[j]^mul(A[j],A[i]^A[j]),sq(A[i]^A[j])) if i!=j else 0
        coeff={i:[diff(i,j) for j in range(2*h)] for i in sorted_ids}
        def mismatch(x,y,full=False,marked=False):
            C=[act(i,z) for z in (x,y) for i in H]
            def sign(i):
                Z=C[i]^total(mul(t,sq(C[i]^w)) for t,w in zip(coeff[i],C))
                if marked:Z^=A[i]
                return L.solve(project(Z))
            if not full:
                return total(map(sign,pair))&1
            signs=list(map(sign,range(2*h)))
            bits=0
            for t in G:
                def key(i):
                    y=fold(tags[i]*t)
                    if c is None:return -y
                    return int({-1:3*y<p, 1:6*y<p, 2:False,-2:True}[c]),y
                ids=sorted(range(2*h),key=key)
                for u,v in zip(ids[::2],ids[1::2]):
                    bits=2*bits+(((signs[u]^signs[v])>>(t-1))&1)
            return bits
        # Branch masks are the only unknowns for H inside D.
        def test(u,flip=0):
            def C(i):
                x=mul(sq(u),mul(A[i],S^A[i]))
                return invAS(project(x))
            return mismatch(C(0),C(h)^flip)
        row=sum(mismatch(0,y^act(k,y))<<l for l,y in enumerate(basis))
        # Control using all pairs and all embeddings, outside the compressed proof.
        full=System()
        for y in basis:full.put(mismatch(0,y,True))
        assert len(full)==2
        assert row in (3,5,6)
        deep=test(one)
        shallow=None
        if c in (1,-1):
            z=z0^act(k,z0)
            assert z^sq(z)==S
            invS=recip(S)
            zero=one^mul(S,invS)
            assert not zero
            u=mul(z,invS)^zero
            assert mul(S,sq(u))^u==one
            shallow=test(u,mul(z,zero))
            # Independent labelling by a common radical in the marked model.
            radical=z0^invAS(project(A[0]))
            assert norm(radical)==z0
            assert radical^sq(radical)==A[0]^total(act(i,s) for i in U)
            for bit in [0,*basis]:
                shifted=radical^bit
                direct=mismatch(shifted,act(k,shifted),marked=True)
                closed=test(mul(z^bit^act(k,bit),invS))
                assert direct==closed==shallow^mismatch(0,bit^act(k,bit))
        rows[k]=row,deep,shallow
        print(k,tuple(tags[i] for i in pair),format(row,f'0{b}b'),deep,shallow,flush=True)
    # Rows on the same three unknowns. Any two distinct ones force a constant.
    assert len({a for a,_,_ in rows.values()})>=2
    assert any(y for _,y,_ in rows.values())
    if c in (-1,1):
        equations=System()
        contradictions=[equations.put(a,rhs) for a,_,rhs in rows.values()]
        assert any(contradictions)
        if c==1:
            assert len({a for a,_,_ in rows.values()})==3
    return rows

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    print("k  first pair  row  deep mismatch  shallow offset")
    for c in (None,1,-1,2,-2):
        check(307,3,c,[11,21,23])
