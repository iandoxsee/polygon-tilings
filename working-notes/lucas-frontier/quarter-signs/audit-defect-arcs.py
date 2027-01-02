"""Prime signature-defect checks adapted from audit-zero-signs.py. Standard Python 3, assertions on."""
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

    units=[(one,allbits)]
    for a in range(1,p,2):
        units.append((s(a)^s(1),sum((i*a//p%2)<<(i-1) for i in I)))
    # Certify the ordinary group, sign and digit ranks.
    def rank(rows):
        piv={}
        for v in rows: insert(piv,v,0)
        return len(piv)
    ranks=[rank(row) for row in ([s for l,s in units],[l for l,s in units],[(l<<d)^s for l,s in units])]
    print(p,'signature, digit and joint ranks',ranks,'of',d,flush=True)
    assert ranks==[d-3,d-3,d]
    # Every possible unknown signature is constant on seventh-power cosets.
    H={fold(pow(i,7,p)) for i in I}
    assert len(H)*7==d
    rows=[s for l,s in units]
    cosets={sum(1<<(j-1) for j in {fold(k*i) for i in H}) for k in I}
    assert len(cosets)==7
    for C in cosets:
        a=C&-C
        rows.extend(a^(1<<i) for i in indices(C))
    assert rank(rows)==ranks[0]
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

    def evaluate(j,c):
        a,b,e,g=1,2,j,fold(2*j)
        def match(h):
            return h(a,e)^h(b,g), h(a,g)^h(b,e), h(a,b)^h(e,g)
        R,T,S=match(lambda i,j:edge(i,j)^denom(i,c)^denom(j,c))
        X,Y,Z=match(lambda i,j:tr(mul(root(i,c),root(j,c))))
        if X==Y==Z:return False
        def order(i):
            t=[fold(i*k) for k in (a,b,e,g)]
            flip=0 if c in (None,2,-2) else sum(6*x<p*(1 if c==1 else 2) for x in t)%2
            u,v,w,z=t
            return ((u<w)^(v<z)^flip) | (((u<z)^(v<w)^flip)<<1) | (((u<v)^(w<z)^flip)<<2)
        least=[0,0,0]
        for i in I:
            h=order(i)
            least[0 if h&3==0 else 1 if h&5==5 else 2]|=1<<(i-1)
        if any(not C&~m for C in cosets for m in least):return False
        cols=[mul(w,t) for t in (R^T,R) for w in mask[:-1]]
        rows=[]
        for l,sig in units:
            hit=sum((((l&col).bit_count()//2)%2)<<i for i,col in enumerate(cols))
            rows.append(((sig&~least[0])<<len(cols))^hit)
        return rank(rows)-rank([v>>len(cols) for v in rows])==len(cols)
    js=[next(j for j in (3,4) if evaluate(j,c)) for c in (None,1,-1,2,-2)]
    print(p,"f,r,first successful j per center",f,r,js,flush=True)

if __name__=='__main__':
    assert __debug__
    for p in [113,953,2297]:
        check(p)
