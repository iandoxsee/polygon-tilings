"""Finite arithmetic checks of the branch construction, not its global hypotheses.

The square-class labels and occupied sign patterns are synthetic. The integer
checks use Laurent polynomials. A separate finite-field calculation specializes
Z first, then solves the resulting smaller system and computes its exact norm.
"""
from itertools import combinations
from math import comb, isqrt
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = 1009
assert all(P%j for j in range(2,isqrt(P)+1))

def char(mask,sign):
    return (-1)**((mask&sign).bit_count()%2)

def data(labels,signs):
    t=len(labels)
    masks=[]
    for a in range(1<<t):
        cls=0
        for i,l in enumerate(labels):
            if a>>i&1:
                cls ^= l
        if not cls and a.bit_count()%2==0:
            masks.append(a)
    allchars=sorted({tuple(char(a,s) for a in masks) for s in range(1<<t)})
    seen=sorted({tuple(char(a,s) for a in masks) for s in signs})
    return masks, allchars, seen

# Laurent polynomials as {exponent: coefficient}, exact integers.
def addto(a,b,u=1):
    for j,v in b.items():
        a[j]=a.get(j,0)+u*v
        if not a[j]: del a[j]

def mul(a,b):
    c={}
    for j,v in a.items():
        for k,w in b.items():
            c[j+k]=c.get(j+k,0)+v*w
    return {j:v for j,v in c.items() if v}

def jets(m,s,t):
    # Coefficients of S_m(4T), computed by its square equation.
    f=[{0:1}]
    for i in range(1,t+1):
        if m>>(i-1)&1:
            f.append({})
            for j in range(len(f)-1,0,-1):
                addto(f[j],mul(f[j-1],{0:2,i:s,-i:s}),-4)
    out=[{0:1}]
    for j in range(1,2*t+1):
        z=f[j].copy() if j<len(f) else {}
        for k in range(1,j):
            addto(z,mul(out[k],out[j-k]),-1)
        assert all(x%2==0 and z.get(-h)==x and abs(h)<=t*j for h,x in z.items())
        out.append({h:x//2 for h,x in z.items()})
    return out

def integer_rows(t,masks,seen,s):
    series={m:jets(m,s,t) for m in masks}
    # Observed characters only flip entire blocks of columns, so one row
    # calculation suffices per (T degree, Z degree).
    w=2*t*t
    maximum=0
    for j in range(2*t):
        for h in range(2*w+1):
            total=0
            for m in masks:
                for k in range(min(j,t)+1):
                    c=series[m][j-k]
                    size=abs(c.get(h,0))
                    size+=sum(abs(c.get(h-u,0)+c.get(h+u,0)) for u in range(1,w+1))
                    total+=size*4**k
            maximum=max(maximum,total)
    assert maximum<=1<<(12*t)
    # Exhibit an actual Laurent solution. For a pair of equal observed signs
    # expand (sqrt(A)-sqrt(B))^(2t), retaining its even and odd powers.
    i,j=next((i,j) for i,j in combinations(range(1,t+1),2)
             if (a:=(1<<(i-1))|(1<<(j-1))) in masks and
             all(c[masks.index(a)]==1 for c in seen))
    a=(1<<(i-1))|(1<<(j-1))
    def power(i,r):
        f=[{0:1}]
        for _ in range(r):
            f.append({})
            for k in range(len(f)-1,0,-1):
                addto(f[k],mul(f[k-1],{0:2,i:s,-i:s}),-1)
        return f
    coeff={m:[{} for _ in range(t+1)] for m in (0,a)}
    for r in range(2*t+1):
        m=a if r%2 else 0
        for b,x in enumerate(power(i,(2*t-r)//2)):
            for c,y in enumerate(power(j,r//2)):
                addto(coeff[m][b+c],mul(x,y),(-1)**r*comb(2*t,r))
    for blocks in coeff.values():
        for block in blocks:
            assert all(abs(j)<=w and block.get(-j)==v and abs(v)<=1<<(12*t+2)
                       for j,v in block.items())
    for r in range(2*t+1):
        val={}
        for m,blocks in coeff.items():
            for k in range(min(r,t)+1):
                addto(val,mul(blocks[k],series[m][r-k]),4**k)
        assert bool(val)==(r==2*t)
    return maximum

# Finite field polynomials in T, coefficient order increasing.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def times(a,b):
    if not a or not b:return []
    out=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        if v:
            for i,w in enumerate(b):
                out[i+j]+=v*w
    return trim([v%P for v in out])

def plus(a,b,c=1):
    a=a[:]+[0]*max(0,len(b)-len(a))
    for j,x in enumerate(b):a[j]=(a[j]+c*x)%P
    return trim(a)

def linear_kernel(rows,rng):
    # Gaussian elimination after specialization. Free coordinates chosen
    # reproducibly to exercise more than a single pair of masks.
    size=len(rows[0])
    pivots=[]
    for j in range(size):
        a=len(pivots)
        b=next((i for i in range(a,len(rows)) if rows[i][j]),None)
        if b is None:continue
        rows[a],rows[b]=rows[b],rows[a]
        inv=pow(rows[a][j],-1,P)
        rows[a]=[x*inv%P for x in rows[a]]
        for i in range(a+1,len(rows)):
            z=rows[i][j]
            if z:rows[i]=[(x-z*y)%P for x,y in zip(rows[i],rows[a])]
        pivots.append(j)
    assert len(pivots)<size
    v=[rng.randrange(P) for _ in range(size)]
    for j,r in reversed(list(zip(pivots,rows))):
        v[j]=0
        v[j]=-sum(x*y for x,y in zip(v,r))%P
    assert any(v)
    return v

def norm(t,coefs,rads,masks):
    # Eliminate independent sign flips directly in the multiquadratic algebra.
    now=dict(zip(masks,coefs))
    degree=1
    for i in range(t):
        if not any(a>>i&1 for a in now):continue
        out={}
        for a,u in now.items():
            for b,v in now.items():
                if (a^b)>>i&1:continue
                prod=times(times(u,v),rads[a&b])
                out[a^b]=plus(out.get(a^b,[]),prod,char(b,1<<i))
        now=out
        degree*=2
    assert degree==len(masks) and list(now)==[0] and now[0]
    return now[0]

def finite_test(t,masks,chars,seen,s,z):
    slopes=[(2+s*(pow(z,i,P)+pow(z,-i,P)))%P for i in range(1,t+1)]
    assert len(set(slopes))==t and all(slopes)
    rads={0:[1]}
    for m in range(1,1<<t):
        bit=m&(-m)
        rads[m]=times(rads[m-bit],[1,-slopes[bit.bit_length()-1]])
    bound=3*t*len(masks)//2
    # Solve S(T)^2=F(T) over F_P. Extend up to the norm degree for
    # valuation checks after solving for the specialized coefficients.
    series=[]
    for m in masks:
        f=rads[m]
        a=[1]
        for j in range(1,bound+1):
            v=f[j] if j<len(f) else 0
            a.append(((v-sum(a[k]*a[j-k] for k in range(1,j)))*pow(2,-1,P))%P)
        series.append(a)
    rows=[]
    for chi in seen:
        for j in range(2*t):
            rows.append([(w*a[j-k])%P if k<=j else 0
                         for w,a in zip(chi,series) for k in range(t+1)])
    v=linear_kernel(rows,Random(157*t+31*s+z))
    coeff=[trim(v[i:i+t+1]) for i in range(0,len(v),t+1)]
    poly=norm(t,coeff,rads,masks)
    assert len(poly)-1<=bound
    # Independently evaluate every character and compare the norm with
    # the product of their Taylor series through the full degree bound.
    words=[times(b,a) for b,a in zip(coeff,series)]
    product=[1]
    orders={}
    for chi in chars:
        g=[]
        for w,c in zip(words,chi):
            g=plus(g,w,c)
        g=trim(g[:bound+1])
        assert g
        orders[chi]=next(i for i,v in enumerate(g) if v)
        product=trim(times(product,g)[:bound+1])
    assert product==poly
    assert sum(orders.values())==next(i for i,v in enumerate(poly) if v)
    assert 2*t<=min(orders[chi] for chi in seen)<=24*t
    return len(poly)-1,sum(orders.values()),min(orders[chi] for chi in seen)

def run(labels,signs):
    t=len(labels)
    for u in range(1,t):
        m,_,b=data(labels[:u],signs)
        assert len(m)<8*len(b)
    masks,chars,seen=data(labels,signs)
    E,R=len(masks),len(seen)
    assert 8*R<=E<=16*R and len(chars)==E
    assert all((a^b) in masks for a in masks for b in masks)
    for x in chars:
        for y in chars:
            assert sum(a*b for a,b in zip(x,y))==(E if x==y else 0)
    rows=R*2*t*(4*t*t+1)
    cols=E*(t+1)*(2*t*t+1)
    assert cols>2*rows
    maxrow=max(integer_rows(t,masks,seen,s) for s in (-1,1))
    tests=[finite_test(t,masks,chars,seen,s,z) for s in (-1,1) for z in (2,5,17)]
    fmt=lambda vs:f'{min(vs)}..{max(vs)}'
    print(f't={t} E={E} R={R} rows<={rows} cols={cols} maxL1={maxrow} '
          f'norm_degree={fmt([x[0] for x in tests])} '
          f'norm_order={fmt([x[1] for x in tests])} '
          f'first_seen_order={fmt([x[2] for x in tests])}',flush=True)

if __name__=="__main__":
    print("Synthetic labels, integer Laurent rows and specialized finite-field checks")
    for labels,signs in [([0]*4,[0]),([0]*5,[0,1]),([0]*6,[0,1,2]),
                         ([0]*6,[0,1,2,4]),([0,1,2,0,0,0],[1])]:
        run(labels,signs)
    print("Passed 10 integer Laurent systems and 30 specialized systems over F_1009")
