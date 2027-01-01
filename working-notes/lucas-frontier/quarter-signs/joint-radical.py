"""One radical, all triangles. Requires SymPy. Run with assertions enabled."""
from itertools import combinations
from functools import reduce
from operator import xor
from sympy import primitive_root, isprime
def add(L):return reduce(xor,L,0)

def run(p,c,h=None):
    assert isprime(p) and p>=11
    d=p//2
    if h is None:h=d
    assert d%h==0 and h>=4
    g=pow(int(primitive_root(p)),d//h,p)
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

    tags=[fold(pow(g,j,p)) for j in range(h)]
    assert len(set(tags))==h
    def normal(x):
        return ((x>>1)^(-(x&1)))&((1<<d)-1)

    units=[(normal(1),(1<<d)-1)]
    for j in range(2,d+1):
        l=1^div(eta(1),eta(1)^eta(j))
        sig=sum((fold(i*j)>i)<<(i-1) for i in range(1,d+1))
        units.append((normal(l),sig))
    A=[];D=[]
    for i in tags:
        a=eta(i);da=1
        if c is not None:
            da^=(c*(c+1)//2)%2
            if c%2:da^=a
            a=inv(a^(c%2))
            da=mul(da,sq(sq(a)))
        A.append(a);D.append(da)
    def edge(i,j):
        # L(a_j-a_i)
        return div(D[i]^D[j]^mul(A[i],A[i]^A[j]),sq(A[i]^A[j]))
    # Mask bits are coefficients on doubling cycles of the normal basis.
    seen=set()
    masks=[]
    for j in range(1,d+1):
        if j in seen:continue
        orbit={fold(j*pow(2,i,p)) for i in range(order)}
        seen |= orbit
        masks.append(add(eta(i) for i in orbit))
    r=len(masks)
    assert r*order==d and add(masks)==1
    rhs=normal(A[0]^A[1])
    particular=0
    for z in masks:
        j=(normal(z)&-normal(z)).bit_length()
        a=j; bit=0
        for _ in range(order):
            bit ^= (rhs>>(a-1))&1
            if bit:particular^=eta(a)
            a=fold(2*a)
    piv={}
    def impose(row):
        # A global negation of the chosen generator root always survives.
        assert ((row >> 1).bit_count() & 1)==0
        while row and row.bit_length() in piv:row ^= piv[row.bit_length()]
        if row:piv[row.bit_length()]=row
    if sq(particular)^particular!=A[0]^A[1]:
        impose(1)
        particular=0
    # Coordinates, from lowest bit: shallow flag, masks, real generator signs.
    def partial(z):
        v=[0]
        for a in tags:v.append(v[-1]^sigma(z,a))
        return v
    B=[partial(z) for z in [particular]+masks]
    R=[]
    for t in range(1,d+1):
        q=[0]
        for a in tags:q.append(q[-1]^(1<<(r+fold(a*t))))
        R.append(q)
    for q in R:
        impose(q[h]^add((b[h]&1)<<i for i,b in enumerate(B)))
    for l in range(1,p):
        impose(add(((b[h]>>l)&1)<<i for i,b in enumerate(B)))
    def triangle(i,j):
        ee=[(l,u,edge(l,u)) for l,u in [(0,i),(i,j),(j,0)]]
        return [normal(add(sq(b[l])^mul(sq(b[l]^b[u]),Dji)
            for l,u,Dji in ee)) for b in B]
    def signs(i,j):
        signs=[]
        for t,q in enumerate(R,1):
            def key(l):
                a=fold(tags[l]*t)
                if c is None:return -a
                return (int({2:False,1:6*a<p,-1:3*a<p,-2:True}[c]),a)
            signs.append(q[sorted([0,i,j],key=key)[1]])
        return signs

    count=0
    def report():
        return 1 in piv,r-sum(i in piv for i in range(2,r+2)),count
    for i,j in combinations(range(1,h),2):
        tri=triangle(i,j); s=signs(i,j)
        if (i,j)==(1,2):
            base=tri; ref=s; continue
        count+=1
        cols=[x^y for x,y in zip(base,tri)]
        rows=[x^y for x,y in zip(ref,s)]
        for L,U in units:
            word=sum(((x&L).bit_count()%2)<<l for l,x in enumerate(cols))
            while U:
                a=U&-U; U^=a
                word ^= rows[a.bit_length()-1]
            impose(word)
        if (report()[1]==1 and (report()[0] or c in (-2,2))) or count>=4:break
    assert report()[1]>=1
    return r,report()


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    print('p places | triangle comparisons at infinity 1 -1 2 -2')
    for p in [17,19,127,163,241,277,307,349,397,491,641,1009,1021]:
        counts=[]
        for c in (None,1,-1,2,-2):
            places,(shallow_excluded,deep_dimension,n)=run(p,c)
            assert deep_dimension==1
            assert shallow_excluded==(c not in (2,-2))
            counts.append(n)
        print(p,places,'|',*counts,flush=True)
