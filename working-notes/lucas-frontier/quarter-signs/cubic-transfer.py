"""A direct cubic norm comparison, adapting bridge651.py to prime conductor."""
from math import gcd,isqrt,prod
from itertools import product

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def rank(vectors):
    rows={}
    for v in vectors:
        while v and v.bit_length() in rows:v ^= rows[v.bit_length()]
        if v:rows[v.bit_length()]=v
    return len(rows)
def label(p,abc):return sum(x*y for x,y in zip(p,abc))
def rotate(x):return x[1:]+x[:1]

def compare(f,g):
    assert prime(f) and f%12==1 and f//12%2==1
    assert len({pow(g,i,f) for i in range(f-1)})==f-1
    chi=lambda a: [pow(g,j*(f-1)//3,f) for j in range(3)].index(pow(a,(f-1)//3,f))
    base=[q for q in range(2,2*f//9+1) if prime(q)]
    aux=[i*f+1 for i in range(2,200,2) if prime(i*f+1)][:5]
    assert len(aux)==5 and any(q%4==3 for q in aux)
    for ell in aux:
        w=next(w for w in range(2,ell) if pow(w,f,ell)==1)
        eta=[(pow(w,i,ell)+pow(w,-i,ell))%ell
             for i in (pow(g,j,f) for j in range(f//2))]
        assert len(set(eta))==f//2
        squares={i*i%ell for i in range(1,ell)}
        for v in (None,1,-1):
            def ok(x):
                bits=[None]*6
                for i,t in enumerate(eta):
                    z=1 if x is None else x-t
                    if not z:continue
                    if v is not None:z*=v-t
                    b=(z%ell) in squares
                    if bits[i%6] is None:bits[i%6]=b
                    elif b!=bits[i%6]:return False
                assert x not in eta and len(set(bits))==1
                return True
            passed=[x for x in [None,*range(ell)] if ok(x)]
            assert passed==([None,2,ell-2] if v is None else [v%ell])
    print('period six screen',f,g,aux,flush=True)
    cosets=[[i for i in range(f) if gcd(i,f)==1 and chi(i)==u] for u in range(3)]
    mu=-1
    def mul(u,v):
        c=[0]*f
        for x in cosets[u]:
            for y in cosets[v]:c[(x+y)%f]+=1
        t=c[0]
        assert all(len({c[i] for i in row})==1 for row in cosets)
        return tuple(c[row[0]]+mu*t for row in cosets)
    table=[[mul(a,b) for b in range(3)] for a in range(3)]
    def cross(x,y):
        return tuple(sum(x[a]*y[b]*table[a][b][i] for a in range(3) for b in range(3)) for i in range(3))
    def norm(x):
        result=cross(cross(x,rotate(x)),rotate(rotate(x)))
        assert len(set(result))==1
        return abs(result[0])
    # trace pairings
    d=[[mu*sum(v) for v in row] for row in table]
    assert sum(d[0][i]*(d[1][(i+1)%3]*d[2][(i+2)%3]-d[1][(i+2)%3]*d[2][(i+1)%3]) for i in range(3))==f*f
    splits=[p for p in base if f%p and chi(p)==0]
    maps={}
    for p in splits:
        for a,b in product(range(p),repeat=2):
            x=(a,b,(mu-a-b)%p)
            if all((x[i]*x[j]-label(x,table[i][j]))%p==0 for i in range(3) for j in range(3)):
                assert rotate(x)!=x
                maps[p]=x
                break
        assert p in maps
    for p in aux:
        assert prime(p) and (p-1)%f==0
        w=next(w for w in range(2,p) if pow(w,f,p)==1)
        maps[p]=tuple(sum(pow(w,i,p) for i in row)%p for row in cosets)
    target=2*(1+len(splits))
    print('conductor',f,'split',splits,'target',target,flush=True)
    vec=[]
    for size in range(1,36):
        for x in product(range(-size,size+1),repeat=3):
            if max(map(abs,x))!=size or x<=rotate(x) or x<=rotate(rotate(x)) or gcd(*x)>1:continue
            t=norm(x)
            if not t:continue
            vals={}
            for p in base:
                while t%p==0:
                    vals[p]=1-vals.get(p,0)
                    t//=p
            if t!=1:continue
            v=[0,0,0]
            for p in splits+aux:
                if p in splits and p not in vals:
                    v=[8*w for w in v];continue
                y=maps[p];res=[label(row,x)%p for row in (y,rotate(y),rotate(rotate(y)))]
                if p in aux:
                    signs=[pow(a,(p-1)//2,p)==p-1 for a in res]
                elif res.count(0)!=1:break
                else:signs=[a==0 and vals[p] for a in res]
                for k in range(3):
                    v[k]=v[k]*8+sum((signs[(i+k)%3]^signs[(i+k+1)%3])<<i for i in range(3))
            else:
                # Align blocks even for primes not dividing the norm
                vec.extend(v)
        print(size,rank(vec))
        if rank(vec)==target:return
    assert False


if __name__=='__main__':
    assert __debug__
    for p in (709,853):
        g=next(j for j in range(2,p) if len({pow(j,k,p) for k in range(p-1)})==p-1)
        compare(p,g)
