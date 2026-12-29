"""Audit the three interval images and the one-bit obstruction over F_2.

Run with Python 3.10+ from this directory. Rows carry all targets in parallel.
"""
from collections import Counter
from math import gcd
from pair_fold import dist, extend, offset, reduce_rows, pairs

def rank(columns):
    basis={}
    for x in columns:
        while x and x.bit_length() in basis:
            x^=basis[x.bit_length()]
        if x:
            basis[x.bit_length()]=x
    return len(basis)

def defect(A,P,S):
    """Codimension in the product of the two separately attainable images."""
    return rank(A+P)+rank(A+S)-rank(A)-rank(A+P+S)

def test(p,s):
    m=p*s
    n=m//2
    U,cases,T=extend(p,s)
    N=len(U)
    active=(1<<len(cases))-1
    changes=[[] for _ in range(n+1)]
    row=[]
    for v in range(1,n+1):
        b=0
        for i,j in enumerate(U):
            k=dist(v*j,m)
            if k<=j:
                b|=1<<i
            changes[k].append((v,1<<i))
        row.append(b)
    R=[0]+[(1<<N)-1]*n
    counts=Counter()
    for a in range(n+1):
        for v,mask in changes[a]:
            row[v-1]^=mask
            R[v]^=mask
        O=offset(p,s,a,U)
        F=[(row[v-1]^O[1+v]^O[m+1-v],T[1+v]^T[m+1-v]) for v in range(2,n+1)]
        live=reduce_rows(F,active)
        if not live:
            continue
        A=[R[v] for v in U]
        P=[R[s*v] for v in range(1,p//2+1)]
        S=[R[p*v] for v in range(1,s//2+1)]
        d=defect(A,P,S)
        assert d in (0,1)
        tag='invertible' if rank(A)==N else ('coupled' if d else 'singular')
        # Eliminate the upper Z rows first. Rows with Z-part zero constrain Y.
        # The remaining P- and S-rows describe affine lower images on ker(A).
        def full(v):
            b=sum((((v*j+a)//m+(v+1)*j//m)%2)<<i for i,j in enumerate(U))
            return R[v],b^O[1+v],T[1+v]
        basis={}
        def reduce_row(z,b,w):
            while z and z.bit_length() in basis:
                xx,bb,ww=basis[z.bit_length()]
                z^=xx
                b^=bb
                w^=ww
            return z,b,w
        upper=F.copy()
        for v in U:
            z,b,w=reduce_row(*full(v))
            if z:
                basis[z.bit_length()]=z,b,w
            else:
                upper.append((b,w))
        def lower(l,r):
            extra=[]
            pivots={}
            kept=[]
            for v in range(1,r//2+1):
                z,b,w=reduce_row(*full(l*v))
                while z and z.bit_length() in pivots:
                    xx,bb,ww=pivots[z.bit_length()]
                    z^=xx
                    b^=bb
                    w^=ww
                if z:
                    pivots[z.bit_length()]=z,b,w
                    kept.append((z<<N|b,w))
                else:
                    extra.append((b,w))
            return extra,kept
        ep,kp=lower(s,p)
        es,ks=lower(p,s)
        after=reduce_rows(upper,live)
        separate=reduce_rows(upper+ep+es,after)
        joint=reduce_rows(upper+ep+es+kp+ks,separate)
        assert d or joint==separate
        for step,mask in [('F',live),('upper',after),('separate',separate),('joint',joint)]:
            counts[tag,step]+=mask.bit_count()
        if joint:
            assert (p,s,a)==(3,5,5)
            assert [c for i,c in enumerate(cases) if joint>>i&1]==[(7,1),(8,1)]
    return counts

if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(3) as pool:
        results=pool.starmap(test,pairs(600))
    total=sum(results,Counter())
    print('type F upper separate joint')
    for tag in ['invertible','singular','coupled']:
        print(tag,*(total[tag,k] for k in ['F','upper','separate','joint']))
