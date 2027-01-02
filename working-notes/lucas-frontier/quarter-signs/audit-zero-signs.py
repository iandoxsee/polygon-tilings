"""Real signature test over the split cubic. Standard Python 3, assertions on."""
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
    assert not y


def check(p):
    assert p%24==17 and all(p%i for i in range(2,isqrt(p)+1))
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
    basis={}
    insert(basis,one,allbits)
    for a in range(1,p,2):
        insert(basis,s(a)^s(1),sum((i*a//p%2)<<(i-1) for i in I))
    if len(basis)!=d:
        print(p,'digit defect',d-len(basis))
        return
    @cache
    def sign(x):
        v=0
        while x:
            u,w=basis[x.bit_length()]
            x^=u
            v^=w
        return v
    D=[]
    mask=[]
    used=set()
    for j in I:
        if j in used:
            continue
        z=j
        v=0
        while z not in used:
            if j==1:
                D.append(z)
            used.add(z)
            v ^= eta(z)
            z=fold(2*z)
        assert mul(v,v)==v
        mask.append(v)
    f,r=len(D),len(mask)
    # Align the orbit basis with powers of 3 in the independent audit.
    if p in (1601,1889):
        mask=[next(w for w in mask if eta(pow(3,i,p)) & w) for i in range(r)]
        assert len(set(mask))==r
    assert f*r==d and r>1 and f%2==0
    @cache
    def tr(x):
        y=0
        for w in mask:
            if (x&w).bit_count()//2%2:
                y^=w
        return y

    @cache
    def root(i,c):
        if c is None:
            return eta(i)
        k=2 if c%2==0 else 3
        t=s(i)^s(k*i%p)
        assert mul(t,eta(i)^(one if c%2 else 0))==one
        return t
    @cache
    def edge(i,j):
        # Digit of eta_i - eta_j.
        a=fold((i+j)*pow(2,-1,p))
        b=fold((i-j)*pow(2,-1,p))
        return mul(eta(j),mul(root(a,2),root(b,2)))
    @cache
    def denom(i,c):
        if c in (None,2,-2):
            return 0 # discarded common factor
        a=root(i,c)
        return a if c==-1 else a^mul(a,a)
    @cache
    def masked(x,w):
        return sign(mul(x,w))
    def evaluate(L,c):
        a,b,e,g=L
        def match(h):
            return h(a,e)^h(b,g), h(a,g)^h(b,e), h(a,b)^h(e,g)
        R,T,S=match(lambda i,j:edge(i,j)^denom(i,c)^denom(j,c))
        X,Y,Z=match(lambda i,j:tr(mul(root(i,c),root(j,c))))
        no_trace=X==Y==Z
        nr,nt,ns=sign(R),sign(T),sign(S)
        least0=(~(nr|nt))&allbits
        leastR=nr&ns
        leastT=nt&~ns
        assert (least0|leastR|leastT)==allbits
        def column(w,h):
            x=R^T if not h else R
            return least0&masked(x,w)
        assert column(one,0)==column(one,1)==0
        cols=[column(w,h) for h in range(2) for w in mask[:-1]]
        pivot={}
        rows=[]
        for i in range(1,p//48+1):
            assert (least0>>(i-1))&1
            val=sum(((x>>(i-1))&1)<<j for j,x in enumerate(cols))
            n=len(pivot)
            insert(pivot,val,0)
            if len(pivot)>n:
                rows.append(i)
            if len(rows)==2*(r-1):
                if no_trace:
                    return 'zero trace'
                return [(i,sum(((x>>(i-1))&1)<<j for j,x in enumerate(cols))) for i in rows]

        return 'rank '+str(len(rows))+' of '+str(2*(r-1))
    if f>=9:
        for c in (None,1,2):
            full,valid={},{}
            ts={}
            for j in I:
                z=tr(mul(root(1,c)^root(2,c),root(j,c)^root(fold(2*j),c)))
                ts[j]=z
                insert(full,z,0)
                if len({1,2,j,fold(2*j)})==4:
                    insert(valid,z,0)
            assert ts[1]==0 and ts[2]==ts[fold(pow(2,-1,p))]
            assert len(full)==r and len(valid)>=r-1
            if c is None:
                assert len(valid)==r-1
            print(p,'center',c,'rank all, valid',len(full),len(valid))
    print(p,f,r,'j=4',*[evaluate([1,2,4,8],c) for c in (None,1,-1,2,-2)],flush=True)
    print(p,'j=3 infinity',evaluate([1,2,3,6],None))


if __name__=='__main__':
    assert __debug__
    for p in [137,521,1601,1889]:
        check(p)
