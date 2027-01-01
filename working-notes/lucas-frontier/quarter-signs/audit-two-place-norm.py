"""Small two-place test in the basis of audit-terminal-trace.py. Standard Python."""
from itertools import combinations
from functools import reduce
from operator import xor

def add(xs):
    return reduce(xor,xs,0)

def insert(space,x):
    while x:
        i=x.bit_length()
        if i not in space:
            space[i]=x
            return
        x^=space[i]

def positions(x):
    while x:
        b=x&-x
        yield b.bit_length()
        x^=b

def check(p):
    d=p//2
    I=range(1,d+1)
    def fold(i):return min(i%p,-i%p)
    def eta(i):
        j=fold(i)
        return (1<<(j-1)) if j else 0
    def by_eta(x,j):
        return add(eta(i+j)^eta(i-j) for i in positions(x))
    one=(1<<d)-1
    orbits={}
    for j in I:
        if j in orbits:continue
        k=j
        block=0
        while not block&eta(k):
            block|=eta(k)
            k=fold(2*k)
        for a in positions(block):orbits[a]=block
    f=orbits[1].bit_count()
    r=d//f
    assert len(set(orbits.values()))==r
    # Componentwise absolute trace lands in the fixed algebra of
    # Frobenius. Keep it in the trace basis, without factoring at 2.
    def trace(x):
        return add(orbits[j] for j in positions(x))
    def product(x,y):
        return add(by_eta(x,j) for j in positions(y))
    def inverse(a):
        piv={}
        for j in I:
            x,y=by_eta(a,j),eta(j)
            while x.bit_length() in piv:
                u,v=piv[x.bit_length()]
                x^=u;y^=v
            assert x
            piv[x.bit_length()]=x,y
        x,y=one,0
        while x:
            u,v=piv[x.bit_length()]
            x^=u;y^=v
        assert product(a,y)==one
        return y
    assert p%16==1 and r==2
    from functools import cache
    inverse=cache(inverse)
    def bits(t):
        u=trace(t)
        return (u&1) | (2 if (u&orbits[1])!=u else 0)
    def family(c):
        @cache
        def root(i):
            return eta(i) if c is None else inverse(eta(i)^(one if c%2 else 0))
        @cache
        def edge(i,j):
            t=product(eta(i),inverse(eta(i)^eta(j)))
            if c==-1:
                t^=root(i)^root(j)
            def delta(i):
                if c is None:
                    return one
                a=root(i)
                a=product(a,a)
                a=product(a,a)
                u=one ^ (one if c*(c+1)//2%2 else 0) ^ (eta(i) if c%2 else 0)
                return product(u,a)
            w=root(i)^root(j)
            q=inverse(w)
            direct=product(delta(i)^delta(j)^product(root(j),w),product(q,q))
            assert bits(direct)==bits(t)
            return bits(t)
        @cache
        def gram(i,j):
            return bits(product(root(i),root(j)))
        def mul(r,t,s,x,y):
            return ((r^t)*x ^ r*y,r*x ^ (r^s)*y)
        for a,b,c0,e in combinations(I,4):
            def sums(l):
                return (l(a,c0)^l(b,e),l(a,e)^l(b,c0),l(a,b)^l(c0,e))
            r,t,s=sums(edge)
            if sum(k in (1,2) for k in (r,t,s))<2:
                continue
            x,y,z=sums(gram)
            if all(mul(r,t,s,u,v)!=(((x^y)>>1)^((x^y)&1)*2,
                                     ((x^z)>>1)^((x^z)&1)*2)
                   for u in range(2) for v in range(2)):
                return (a,b,c0,e)
        return None
    # A full rank check with -1 and the sine quotients.
    span={}
    insert(span,one)
    for a in range(1,p,2):
        # r_a + r_1 represented by summing odd powers of zeta.
        m=add((1<<(a*j%p)) ^ (1<<j) for j in range(1,p,2))
        assert not m&1 and all(((m>>j)^(m>>(p-j)))&1==0 for j in I)
        insert(span,m>>1 & one)
    witnesses=[family(c) for c in (None,-1,1,2,-2)]
    assert all(witnesses)
    print(p,len(span),d,witnesses)

if __name__=='__main__':
    for p in (17,97,193):
        check(p)
