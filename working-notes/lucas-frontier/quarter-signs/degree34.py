"""Check the primitive-prime sign obstruction on exact folded unit labels."""
from math import gcd
from fractions import Fraction
from random import Random

def rank(rows):
    piv={}
    for a in rows:
        while a:
            j=a.bit_length()
            if j not in piv:
                piv[j]=a
                break
            a ^= piv[j]
    return len(piv)

def check(n):
    G=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    index={a:i for i,a in enumerate(G)}
    d=len(G)
    perm=[[index[min((a*y)%n,(-a*y)%n)] for y in G] for a in G]
    # av(y) = row of mismatch for a, omitting y=1.
    av=[sum((ay<a)<<y for y,ay in enumerate(row) if y) for a,row in enumerate(perm)]
    steps=[[0]*d for _ in range(d)]
    for a,row in enumerate(perm):
        for y,ay in enumerate(row):
            if y: steps[ay][a]=1<<y
    total=Fraction()
    ranks=[]
    for k in range(d+1):
        r=rank(av)
        ranks.append(r)
        total+=Fraction(d,2**r)
        for h in range(1,d):
            if all(av[a]!=av[perm[h][a]] for a in range(d)):
                break
        else: raise AssertionError((n,k,'no two-sign certificate'))
        if k in (0,d):
            assert len(set(av))==d
        if k<d:av=[x^y for x,y in zip(av,steps[k])]
    # Try directly to choose one parity vector excluding every assigned root and cut.
    all_choices=range(1,1<<d) if d<=11 else [Random(1000*n+i).getrandbits(d) for i in range(150)]
    neg=[sum((aj<j)<<i for i,aj in enumerate(row)) for j in range(d+1) for row in perm]
    for b in all_choices:
        active=[a for a in range(d) if (b>>a)&1]
        if not active:continue
        bad=set()
        for j in range(d):
            v=0
            for a in active:v ^= neg[perm[a][j]*d+a]
            bad.update((v,v^(1<<j)))
        for k in range(d+1):
            w=0
            for a in active:w ^= neg[k*d+a]
            if w in bad:break
        else:return min(ranks),total,True
    return min(ranks),total,False

if __name__=='__main__':
    tab={n:check(n) for n in range(31,251)}
    print('Two-sign certificate for every cut, indices:',len(tab))
    print('One vector simultaneously excludes every cut:',sum(v[2] for v in tab.values()))
    print('Union estimate below one:',sum(v[1]<1 for v in tab.values()))
    print('Minimum rank across indices and cuts:',min(v[0] for v in tab.values()))
    print('No vector found:',[n for n,v in tab.items() if not v[2]])
