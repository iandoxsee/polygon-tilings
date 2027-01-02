"""Independent transport check. Synthetic cyclic spaces, no Lucas conclusions."""
from functools import reduce
from operator import xor
from random import Random

def add(items):
    return reduce(xor,items,0)

def shift(v,i,n):
    i%=n
    return ((v<<i)|(v>>(n-i)))&((1<<n)-1)

def synthetic(h,m,seed):
    # G=C_n, H order h, V=regular module on G/H.
    n=h*m
    assert n%4==0 and h%2==1
    def project(v):return v^add(shift(v,m*i,n) for i in range(h))
    def expand(mask):return add(mask<<(i*m) for i in range(h))
    # Nonidentity orthogonal equivariant downstairs map.
    def S(v):return v^shift(v,n//4,n)^shift(v,3*n//4,n)
    rng=Random(seed)
    origins=[[rng.getrandbits(m) for i in range(m)] for side in range(2)]
    def mask(u,k):
        return expand(sum((((a&u).bit_count()%2)<<i) for i,a in enumerate(origins[k])))
    # T before changing origins is S composed with a symmetric operator.
    def T(u,d):
        z=expand(u)
        base=shift(d&z,2,n)^(shift(d,-2,n)&z)
        return S(base^(d&mask(u,0)))^(mask(u,1)&S(d))
    columns=[T(1<<j,project(1)) for j in range(m)]
    flips=0
    def transported(u,i):
        w=shift(u,-i,m)
        old=add(c for j,c in enumerate(columns) if (w>>j)&1)
        digit=project(1<<i)
        real=shift(mask(w,1),i,n)^mask(u,1)
        dyad=shift(mask(w,0),i,n)^mask(u,0)
        return shift(old,i,n)^(real&S(digit))^S(dyad&digit)
    for _ in range(500):
        u=rng.getrandbits(m)
        i=rng.randrange(n)
        d=project(1<<i)
        raw=shift(T(shift(u,-i,m),project(1)),i,n)
        flips+=int(raw!=T(u,d))
        v=rng.getrandbits(n)
        assert T(u,project(v))==add(transported(u,j) for j in range(n) if (v>>j)&1)
        x=project(v)
        assert S(S(x))==x
        assert (T(u,x)&S(d)).bit_count()%2==(T(u,d)&S(x)).bit_count()%2
    assert flips>0
    print('H',h,'twist dimension',m,'500 transports checked, omitting sheet corrections failed',flips)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for h,m in [(3,4),(5,8),(7,12),(11,16)]:
        synthetic(h,m,290+m)
