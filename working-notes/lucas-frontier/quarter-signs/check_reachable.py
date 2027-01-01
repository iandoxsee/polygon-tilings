"""Finite checks for reachable.md, using only the standard library."""
from math import gcd


def check(k):
    n=3**k
    m=3*n
    def color(a):
        if a==0:
            return 0
        i=0
        while a%3==0:
            a//=3
            i+=1
        return 2*i+a%3

    def word(a):
        if not a:
            return 0
        return 2+(color(a)&1)

    def mixed(a):
        t=color(a)
        return (2*((t+1)//2)+(t&1)) if t else 0

    # Exact p^e separation including exponents completing the whole orbit.
    for a in range(1,n):
        assert word(a) and word(a)!=word(2*a%n)
        for i in range(1,n+1):
            assert mixed((i-1)*a%n)!=mixed(i*a%n)
        for b in range(1,n):
            for w in (word,mixed):
                assert w(a)^w(b)^w((a+b)%n)
    clique=[0]+[t*3**j for j in range(k) for t in (1,2)]
    assert len(set(map(mixed,clique)))==len(clique)==2*k+1
    for a in clique:
        for b in clique:
            if a!=b:
                assert a%gcd(n,b-a)==0
    # Direct binary row rank of translates of the top cosine word on
    # the even subspace, computed by normalizing at the first column.
    units=[pow(2,j,m) for j in range(n)]
    f=[int(4*min(a,m-a)>m) for a in units]
    basis={}
    for j in range(n):
        v=sum((f[(i+j)%n]^f[j])<<i for i in range(1,n))
        while v and v.bit_length() in basis:
            v^=basis[v.bit_length()]
        if v:
            basis[v.bit_length()]=v
    assert len(basis)==n-1
    print('k',k,'N',n,'translate rank',len(basis),
          'minimum rows p^e',(2*k).bit_length(),'minimum rows p,p²,pq',2)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for k in range(1,7):
        check(k)
