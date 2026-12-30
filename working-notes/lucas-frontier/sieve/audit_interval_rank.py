"""Illustrations for interval-rank.md. Python 3.10+, assertions enabled."""
from collections import Counter
from itertools import permutations
from math import isqrt,log,sqrt


def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))


def lattice_test(q):
    """Count all directions admitting a short difference pair in (4)."""
    assert prime(q)
    B=int(sqrt(q/log(q)))
    P=[i for i in range(B+1,2*B+1) if prime(i)]
    D=B//4
    maxima=[]
    while D:
        quotients={r*pow(s,-1,q)%q for r in range(-D,D+1) if r
                   for s in range(1,D+1)}
        counts=Counter()
        for i,j in permutations(P,2):
            factor=j*pow(i,-1,q)%q
            counts.update(z*factor%q for z in quotients)
        U=2*B*D
        maximum=max(counts.values(),default=0)
        # In the planar case 1+4Ul/q <= 6Ul/q and 1+2U/l <= 3U/l.
        assert maximum<=1 or maximum*q<=18*U*U
        maxima.append((D,maximum))
        D//=2
    print("q, B, (D, maximum over directions)",q,B,maxima)


def rows(q,p,D,L,multipliers):
    inv=pow(p,-1,q)
    def F(x):
        return (min(x%q,-x%q)<=D) ^ (min(inv*x%q,-inv*x%q)<=L)
    def support(i):
        return {x for x in range(q)
                if F(i*x)^F(i*(x+1))^F(i*(x+p))^F(i*(x+1+p))}
    return [support(i) for i in multipliers]


def illustration():
    I=[13,17,19,23]
    sets=rows(1009,47,115,277,I)
    cnt=Counter(x for S in sets for x in S)
    unique=[min(x for x in S if cnt[x]==1) for S in sets]
    shared=sorted(x for x,c in cnt.items() if c>1)[:4]
    print("row weights",[len(S) for S in sets])
    print("unique positions",unique,"shared positions",shared)
    for i,S in zip(I,sets):
        print(i,[int(x in S) for x in unique+shared])
    return I,sets,unique,shared


def degree(G):
    return G.bit_length()-1


def divide(A,B):
    quotient=0
    while degree(A)>=degree(B):
        shift=degree(A)-degree(B)
        quotient^=1<<shift
        A^=B<<shift
    return quotient,A


def gcd(A,B):
    while B:
        A,B=B,divide(A,B)[1]
    return A


def annihilator(seq):
    # Reversed indexing turns forward shift into multiplication by T.
    n=len(seq)
    poly=sum(int(x)<<((-i)%n) for i,x in enumerate(seq))
    modulus=(1<<n)+1
    return divide(modulus,gcd(modulus,poly))[0]


def period_test():
    # Artificial interval examples, not words satisfying the Lucas hypotheses.
    q=12289
    assert prime(q)
    h=q//2
    residues=[]
    x=1
    for _ in range(h):
        residues.append(min(x,q-x))
        x=11*x%q
    assert len(set(residues))==h
    for p,D,L in [(7,400,3017),(37,4800,80),(83,5,0)]:
        z=pow(p,-1,q)
        Y=[(x<=D)^(min(z*x%q,-z*x%q)<=L) for x in residues]
        G=annihilator(Y)
        ranks=[degree(G)]
        for t in (192,6):
            Y=[v^Y[(i+t)%h] for i,v in enumerate(Y)]
            G=divide(G,gcd(G,(1<<t)+1))[0]
            assert len(set(Y))==2 and G==annihilator(Y)
            ranks.append(degree(G))
        print("p, D, L, ranks before and after differences",p,D,L,ranks)


if __name__=="__main__":
    for q in (1009,10007,65537,200003):
        lattice_test(q)
    illustration()
    period_test()
