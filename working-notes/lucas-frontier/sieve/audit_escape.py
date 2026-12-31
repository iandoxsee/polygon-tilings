"""Finite pressure test for the simultaneous all-conductor difference.
A zero means the sparse multiplicative image vanished, not a Lucas failure.
Use all singleton odd subgroups where present, stricter than the theorem."""
from math import gcd
from sympy import factorint, primitive_root
from functools import reduce
from operator import xor

def rows(N, odd):
    units=[j for j in range(1,N//2+1) if gcd(j,N)==1]
    index={j:i for i,j in enumerate(units)}
    def idx(j):
        return index[min(j%N,N-j%N)]
    ms=[1]
    for p,e in factorint(N).items():
        p=int(p)
        if e>1:
            t=1+N//p
        else:
            a=int(primitive_root(p))
            if odd and (p-1)&(p-2):
                a=pow(a,(p-1)&-(p-1),p)
            t=1+(a-1)*(N//p)*pow(N//p,-1,p)
        ms+= [t*h%N for h in ms]
    images=[reduce(xor,(1<<idx(u*m) for m in ms)) for u in units]
    vals=[0]
    for im in images:
        vals.append(vals[-1]^im)
    zeros=0
    for denom in [0,3,6]:
        k=sum(denom*j<N for j in units) if denom else 0
        for l,v in enumerate(vals):
            if k==l or abs(k-l)==len(units):
                continue
            if not v^vals[k]:
                zeros+=1
    return zeros

if __name__=='__main__':
    for odd in [False,True]:
        bad={n:k for n in range(5,4001,2) if (k:=rows(n,odd))}
        print(odd,len(bad),list(bad.items())[-10:])
