"""Run python3 check_distribution.py. Uses exact integer and rational arithmetic."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, prod

def fans(q):
    yield [(1, 0), (0, q)]
    for t in range(q):
        path = [(q, 0), (t, 1)]
        while path[-1][0]:
            (a,b),(u,v) = path[-2:]
            k = (a+u-1)//u
            path.append((k*u-a,k*v-b))
        assert all(a*d-b*c==q for (a,b),(c,d) in zip(path,path[1:]))
        yield path

def transforms(q):
    for path in fans(q):
        for (a,b),(d,f) in zip(path,path[1:]):
            # X = f*c - d*e, Y = -b*c + a*e
            if a%2:
                yield f,-d,-b,a
                if d%2:
                    yield 2*f,-2*d,-b,a
            else:
                assert d%2
                yield -b,a,f,-d

def factors(n):
    m=n
    out=[]
    p=2
    while m>1:
        k=1
        while m%p==0:
            m//=p
            k*=p
        if k>1:
            out.append((p,k))
        p+=1
    return out

def check(K,qs):
    fac=factors(K)
    @cache
    def centered(c,e):
        def term(v):
            s=0
            for i in range(v):
                a,b=c*i%v,e*i%v
                if a:
                    s+=(2*a-v)*(2*b-2*v*(2*b>v))
            return Fraction(-s,8*v)
        z=sum((-1)**sum(bits)*term(K//prod(p**i for i,(p,_) in zip(bits,fac)))
              for bits in product(range(2),repeat=len(fac)))
        assert z.denominator%2
        return z.numerator%2
    def norm(c,e):
        pairs=[]
        for p,m in fac:
            t=e if e%p else c
            assert t%p
            inv=pow(t,-1,m)
            pairs.append((c*inv%m,e*inv%m))
        return tuple(pairs)
    def lift(pairs):
        return tuple(sum(t*(K//m)*pow(K//m,-1,m) for t,(_,m) in zip(coords,fac))%K
                     for coords in zip(*pairs))
    P=list(product(*[[(x,1) for x in range(m)]+[(1,x) for x in range(0,m,p)]
                     for p,m in fac]))
    ix={z:i for i,z in enumerate(P)}
    points=[lift(z) for z in P]
    actual=sum(centered(c,e)<<i for i,(c,e) in enumerate(points))
    rows={}
    synthetic=False
    def add(pairs):
        row=0
        for x,y in pairs:
            row^=1<<ix[norm(x,y)]
        assert synthetic or (row&actual).bit_count()%2==0
        while row:
            i=row.bit_length()-1
            if i not in rows:
                rows[i]=row
                return
            row^=rows[i]
    for c,e in points:
        add([(c,e),(-c,e)])
        add([(c,e),(2*e,c)])
        add([(c,e),(e,c),(c-e,c),(c-e,e)])
    dims={"base":len(P)-len(rows)}
    def hypothetical(ell):
        nonlocal synthetic,rows
        before=rows.copy()
        synthetic=True
        for c in range(K):
            g=gcd(c,K)
            add((x*t,1) for x in [c,g] for t in [1,2,ell,2*ell])
        n=len(P)-len(rows)
        synthetic=False
        rows=before
        return n
    if K%3:
        dims["base+miss3"]=hypothetical(3)
    if K==57:
        dims["base+miss37"]=hypothetical(37)
    for q in qs:
        if K%q==0:
            continue
        matrices=list(transforms(q))
        for c,e in points:
            add((a*c+b*e,d*c+f*e) for a,b,d,f in matrices)
        dims[q]=len(P)-len(rows)
        if K==57:
            dims[f"through{q}+miss37"]=hypothetical(37)
    if K%3:
        dims["miss3"]=hypothetical(3)
    print(K,len(P),dims)

if __name__=="__main__":
    assert __debug__
    for K in [15,21,33,35,55,57,65,77,91,143,187,209,221,45,63,175,105,385]:
        check(K,[3,5,7,11,13,17,19])
