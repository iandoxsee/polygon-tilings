"""Exact certificates for affine5.md. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from math import gcd, isqrt
from itertools import product
from functools import cache

H = [
    (0,1,1,0),(0,2,-5,-2),(0,2,-5,0),(0,2,-1,1),(0,2,5,-2),
    (0,2,5,0),(0,4,-1,2),(1,-1,0,1),(1,0,-1,-2),(1,0,0,-2)
]
L = [
    (0,1,-1,0),(1,-2,-1,0),(1,-2,0,-1),(1,0,-2,-2),(1,0,-2,2),
    (1,0,-1,-2),(1,0,0,-2),(5,-4,0,-1),(5,-2,0,-1),
    (5,0,0,-1),(5,2,0,-1),(5,4,0,-1)
]

def times(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def unit(n):
    assert n
    while n%2==0:n//=2
    while n%5==0:n//=5
    return abs(n)==1

def primitive(row):
    a,b=row
    t=gcd(a,b)*(1 if (a or b)>0 else -1)
    assert unit(t)
    return (a//t,b//t), abs(t)

def root(row):
    return Q(-row[1],row[0]) if row[0] else None

def certificate():
    f_terms=set()
    d_terms=set()
    def emit(M,only_D=False):
        a,b,c,d=M
        assert unit(a*d-b*c)
        A,u=primitive((a,b))
        B,v=primitive((c,d))
        if A>B:
            A,B=B,A
            u,v=10*v,u
        if only_D:
            d_terms.symmetric_difference_update([(A,B)])
            return
        w=Q(u,v)
        while w.numerator%2==0:
            w/=2
            d_terms.symmetric_difference_update([(A,B)])
        while w.denominator%2==0:
            w*=2
            d_terms.symmetric_difference_update([(A,B)])
        f_terms.symmetric_difference_update([(A,B,w)])
    def ar(M):
        emit(times((2,-2,1,0),M))
        emit(times((-1,1,0,1),M),True)
    for M in H:
        for T in [(0,2,1,0),(-2,0,0,1),(1,-1,0,1),(2,0,-1,1)]:
            ar(times(T,M))
    for M in L:
        emit(M)
        emit(times((0,2,1,0),M))
        for T in [(1,0,0,1),(-1,0,0,1),(0,2,1,0),(0,-2,1,0)]:
            ar(times(T,M))
    affine={2:[],10:[],50:[]}
    for A,B,w in f_terms:
        assert A==(0,1)
        affine[10*B[0]/w].append(root(B))
    assert sorted(affine[2])==[-10,-5,-2,-1,0,1,2,5,10]
    assert sorted(affine[10])==[Q(i,5) for i in (-8,-4,4,8)]
    assert sorted(affine[50])==[Q(i,5) for i in (-4,-2,0,2,4)]
    pairs={frozenset((root(u),root(v))) for u,v in d_terms}
    assert len(pairs)==len(d_terms)==58
    for pair in pairs:
        for t in pair:
            if t is not None:
                assert 30%t.denominator==0 and abs(t)<=10
    assert {v for v in pairs if 10 in v or -10 in v}=={
        frozenset((s*10,z)) for s in [1,-1] for z in [None,s*2]}
    print('22 relations give 18 affine terms and 58 support terms.')
    return affine

def rem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

def polycheck(affine):
    def P(a,b,c,t):
        z=0
        for bit,r in zip((a,b,c),(2,10,50)):
            for x in affine[r]:
                j=(50+5*x)*t
                assert j.denominator==1
                z^=bit<<int(j)
        return z
    hist={}
    for b,c,h,k in product([0,1],repeat=4):
        g=pgcd(pgcd(P(1,b,c,1),P(h,1,b,5)),P(k,h,1,25))
        hist[g]=hist.get(g,0)+1
        # The bound used below allows orders dividing 3, 5, 7, 9 or 25.
        assert rem((1<<(4*9*25*7))^1,g)==0
        r=g
        for n in [1,3,5,7,9,25]:
            while (d:=pgcd(r,(1<<n)^1))>1:
                q=0
                while r:
                    s=r.bit_length()-d.bit_length()
                    assert s>=0
                    q^=1<<s
                    r^=d<<s
                r=q
        assert r==1
    print('16 binary gcds by packed coefficients (low bit constant):',
          {hex(g):hist[g] for g in sorted(hist)})

def primes(B):
    return [p for p in range(2,B+1) if all(p%i for i in range(2,isqrt(p)+1))]

@cache
def data(p):
    # Individual bit shifts and XOR, no packed multiplication.
    factors=[q for q in primes(p-1) if (p-1)%q==0]
    g=next(x for x in range(2,p) if all(pow(x,(p-1)//q,p)!=1 for q in factors))
    u=g if g%2 else p+g
    n=(p-1)//2
    word=0
    idx={}
    x=1
    for i in range(n):
        idx[x]=idx[-x%p]=i
        word|=((u*x//p)%2)<<i
        x=x*g%p
    assert len(idx)==p-1
    mask=(1<<n)-1
    def shift(w,t):
        j=idx[t%p]
        return (w>>j)^((w<<(n-j))&mask)
    T=0
    for t in range(p//4+1,p//2+1):
        T^=shift(word,t)
    return T,shift

def peel(B):
    ps=set(primes(B))-{2,5}
    sizes=[len(ps)]
    while True:
        for p in sorted(ps,reverse=True):
            z,shift=data(p)
            for t in ps|{2,5}:
                if t!=p:
                    z^=shift(z,t)
                    if not z:break
            if z:ps.remove(p)
        sizes.append(len(ps))
        if sizes[-1]==sizes[-2]:break
    assert ps=={3}
    print('Peeling through',B,sizes,sorted(ps))
    assert sum(j*x*u//9 for j in [4] for x in [1,2,5,10] for u in [1,5])%2==1
    assert sum(j*x*u//3 for j in [1] for x in [1,2,5,10] for u in [1,5])%2==0

if __name__=='__main__':
    assert __debug__
    polycheck(certificate())
    peel(4801)
