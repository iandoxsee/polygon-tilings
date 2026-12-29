"""Illustrations for reflection-bound.md. Python 3.9+ and NumPy."""
from math import gcd, log, sqrt
import numpy as np


def counts(m):
    steps = np.array([gcd(i,m)==1 for i in range(1,2*m+1)])
    F = np.r_[0, np.cumsum(steps)[1::2]][:m] % 2
    G = np.r_[0, np.cumsum(steps[::2])][:m] % 2
    assert np.array_equal(G, F ^ F[(np.arange(m)*pow(2,-1,m)) % m])
    return F, G


def check(m, s, fs):
    H = gcd(m,s)
    S = m//H
    for mode,f in enumerate(fs):
        def discrepancy(t):
            y = t*pow(1+s*t,-1,m)%m
            return int(f[t] ^ f[y]) ^ int(not mode and gcd(t,m)==1)
        C = S if mode else S*pow(2,-1,m)%m
        D = S*2 if mode else S
        for t in range(m):
            if gcd(1+s*t,m)!=1:
                continue
            w = (t+C)%m
            b = t*pow(1+s*t,-1,m)%m
            coeff = sum((gcd(2*t+i,S)==1) ^ (gcd(2*b+i,S)==1)
                        for i in range(1,D+1,1+mode) if gcd(2*t+i,H)==1)
            if not mode:
                coeff += (gcd(t,m)==1)+(gcd(w,m)==1)
            assert discrepancy(t)^discrepancy(w) == coeff%2


def kloo(q,s):
    x = np.array([i for i in range(q) if (1+s*i)%q])
    y = np.array([int(i)*pow(int(1+s*i),-1,q)%q for i in x])
    phase = np.exp(2j*np.pi*np.outer(np.arange(q),np.arange(q))/q)
    sums = phase[:,x] @ phase[:,y].T
    sums[0,0]=0
    assert np.max(abs(sums)) < 2*sqrt(q)+1e-8


def columns(m,q,fs,k):
    h = m//q
    for f in fs:
        for r in range(h):
            col = f[(r+h*np.arange(q))%m]
            assert sum(abs(np.fft.fft(1-2*col)))/q <= (3+2*log(q))**(2**k)


if __name__=='__main__':
    assert __debug__
    cases=0
    for m in (15,21,35,55,105,165,231,385,1365):
        primes=[p for p in (3,5,7,11,13) if m%p==0]
        fs = counts(m)
        for q in primes:
            columns(m,q,fs,len(primes))
        for s in (1,2,3,5,7,11,15,21,35,55,77,105):
            if s%m:
                check(m,s,fs)
                cases+=1
    for q in (7,11,17,31,43,79,103,127,211):
        for s in (1,2,3,5):
            kloo(q,s)
    G=counts(105)[1]
    assert [int(G[t]^G[(t+5)%105]) for t in (15*4,15*3)]==[0,1]
    print(cases, 'modulus and shift pairs, 36 matrices, and the diagram checked')
