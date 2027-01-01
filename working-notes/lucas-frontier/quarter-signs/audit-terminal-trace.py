"""Independent audit in the real trace basis. Standard Python, assertions on."""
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
    def family(c):
        a=eta(1) if c is None else inverse(eta(1)^(one if c else 0))
        roots=[add(eta(i*j) for i in positions(a)) for j in I]
        U={}
        for z in roots:insert(U,z^a)
        W={}
        # Every quartet is a sum of tests with a fixed anchor
        # in the first pair. Stop as soon as the required rank is met.
        target=r-1 if c is None else 1
        need_odd=c is not None and d/2<len(U)<d-2
        odd=False
        for x in roots[1:]:
            if len(W)>=target and (not need_odd or odd):break
            base=[y for y in roots[1:] if y!=x]
            first=base[0]
            for y in base[1:]:
                t=trace(product(a^x,first^y))
                insert(W,t)
                odd|=bool(t.bit_count()//f%2)
                if len(W)>=target and (not need_odd or odd):break
        if c is None:assert len(W)==r-1 and not odd
        if len(U)>d/2:assert W
        if need_odd:assert odd
        return len(U),len(W),odd
    print(p,d,f,r,*[family(c) for c in [None,1,0]],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    print('p d f r | (span, attained trace rank, odd weight found) infinity, odd, even')
    for p in (17,31,73,127,241,277,307,337,397,641):
        check(p)
