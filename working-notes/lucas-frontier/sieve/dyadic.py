"""Small-prime cases of the half-step argument. Standard Python 3.10+."""
from itertools import groupby
from math import gcd


def blocks(p,m,period):
    # For a fixed gcd, multiplication by l gives the same multiset of
    # remainders. A common residue modulo period fixes parity and any old bit.
    def key(l):
        return gcd(l,m), l%period

    classes = [list(g) for _,g in groupby(sorted(range(2*m),key=key),key)]
    edges = [(g[0],l) for g in classes for l in g[1:]]
    for d in range(m//2):
        bits = [sum(0<2*(w*l%m)<=m for w in (1,2,p,2*p))%2 for l in range(2*m)]
        for b in range(m):
            if gcd(b,m)==1:
                bits = [s^((l*b+d)//m%2) for l,s in enumerate(bits)]
            if all(bits[i]==bits[j] for i,j in edges):
                raise AssertionError((p,m,d,b))
    print("block",p,m,period,"empty")


def direct(p,a,c):
    n = p**a*2**c
    states = [(k,{1:0}) for k in range(n//2)]
    for r in range(3,54,2):
        if r%p==0:
            continue
        val = sum(2*pow(r,-1,n//w)>n//w for w in (1,2,p,2*p))%2
        table = [val]
        for j in range(1,n//2):
            if gcd(j,n)==1:
                val ^= (j*r//n)%2
            table.append(val)
        states = [(k,L) for k,L in states if L.setdefault(r%(2**(c+1)),table[k])==table[k]]
        if not states:
            print("direct",n,"empty by",r)
            return
    raise AssertionError((p,a,c,states[:1]))


if __name__=="__main__":
    blocks(5,10,4)
    for p in (3,7):
        blocks(p,4*p,2)
        blocks(p,2*p*p,4)
        for a in (2,3):
            for c in (2,3):
                direct(p,a,c)
