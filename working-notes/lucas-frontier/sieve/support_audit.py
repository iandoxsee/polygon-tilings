"""Independent orbit sums in residue coordinates, then prefix sums.
See support.md. Python 3.10+ with SymPy. No input files required.
"""
from sympy import primerange, factorint, primitive_root
from math import gcd,prod


def project(p,f):
    # Eliminate the invariant component at each odd prime order.
    n=p-1
    for ell in factorint(n):
        if ell==2:
            continue
        sums={}
        for x in range(1,p):
            key=pow(x,ell,p)
            sums[key]=sums.get(key,0)^f[x]
        assert len(sums)*ell==n
        f=[0]+[f[x]^sums[pow(x,ell,p)] for x in range(1,p)]
    return f


def inspect(p):
    n=p-1
    h=n//2
    if n&(n-1)==0:
        return ['no odd factor']
    H=project(p,[int(x>h) for x in range(p)])
    I=[0]+[H[pow(x,-1,p)] for x in range(1,p)]
    U=[I[x]^I[2*x%p] for x in range(p)]
    if not any(U):
        return ['endpoint']
    v=pow(int(primitive_root(p)),-1,p)
    order=[pow(v,j,p) for j in range(n)]
    logs={x:j for j,x in enumerate(order)}
    def encode(F):
        return int(''.join(str(F[x]) for x in order),2)
    mask=(1<<n)-1
    def times(F,r):
        k=logs[r%p]
        return ((F<<k)&mask)|(F>>(n-k))

    H,I,U=map(encode,(H,I,U))
    # At stage g accumulate S H, O H, S U, O I and the rectangle O S H.
    sh=oh=su=oi=rect=0
    missed=[]
    for g in range(1,h):
        j=g-1-h
        rect ^= times(sh,j)
        oh ^= times(H,j)
        oi ^= times(I,j)
        rect ^= times(oh,g)
        sh ^= times(H,g)
        su ^= times(U,g)
        if su^oi^rect == 0:
            missed.append((g,0))
        if su^oi^rect^times(sh^I,g-h) == 0:
            missed.append((g,1))
    return missed


def multi(p,others):
    # Compare actual slopes with the proposed formula without imposing either law.
    R=prod(others)
    M=p*R
    N=p*M
    ds=[1]
    for s in others:
        ds += [d*s for d in ds]
    h=p//2
    def H(x):
        return int(x%p>h)
    def I(x):
        return H(pow(x,-1,p))
    def B(x,f):
        return sum(f(x*pow(d,-1,p)) for d in ds)%2
    def ref(r):
        return sum(2*pow(r,-1,N//d)>N//d for d in ds+[d*p for d in ds])%2
    D=[0]+[B(x,H) for x in range(1,p)]
    P=[0]+[B(x,I) for x in range(1,p)]
    sample=sorted({k for u in range(p) for k in ((u*M)//2,(u*M)//2+1) if 2*k<N})
    rows={k:set() for k in sample}
    for t in range(2,2*p,2):
        x=-pow(t,-1,p)
        r=1+t*M
        r2=2*r+N
        vals=[0]*p
        single=ref(r)
        pair=single^ref(r2)
        start=1
        for k in sample:
            for j in range(start,k+1):
                if gcd(j,N)>1:
                    continue
                vals[j%p]^=1
                a=r*j//N + t*j//p
                b=r2*j//N + 2*t*j//p + j
                single ^= a&1
                pair ^= (a+b)&1
            g,e=divmod(2*k//M,2)
            v=single+P[x%p]+sum(vals[i*x%p] for i in range(1,g+1))
            w=pair+P[x%p]+P[2*x%p]+sum(vals[i*x%p]^D[i*x%p] for i in range(-h,-h+g+e))
            rows[k].add((v%2,w%2))
            start=k+1
    assert all(len(row)==1 for row in rows.values())
    return (p-1)*len(rows)


if __name__=='__main__':
    bad={}
    ok=0
    for p in primerange(7,5001):
        failed=inspect(p)
        if failed:
            bad[p]=failed
        else:
            ok+=1
    print("orbit method",ok,"passed",bad)
    assert ok==663 and bad=={17:['no odd factor'],31:[(10,1)],257:['no odd factor']}
    print("multiple-prime comparisons",sum(multi(p,r) for p,r in
        [(7,[3,5]),(7,[3,5,11]),(11,[3,5,7]),(13,[3,5,7]),(19,[3,5,7]),(31,[3,5])]))
