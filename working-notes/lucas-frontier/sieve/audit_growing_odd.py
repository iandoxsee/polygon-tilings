"""Finite cross-checks for growing-odd.md. Python 3.9+ with assertions.
Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd, isqrt
from audit_outside import check

def prime(n):
    return n>1 and all(n%p for p in range(2,isqrt(n)+1))

def deficiency(q):
    assert prime(q)
    # Odd units modulo 2q. The cocycle law includes all translates in the span.
    pivots={}
    for u in range(3,2*q,2):
        if u==q: continue
        a=sum(1<<i for i in range(1,(q+1)//2) if (u*i//q)%2)
        while a:
            k=a.bit_length()
            if k not in pivots:
                pivots[k]=a
                break
            a^=pivots[k]
    return (q-1)//2-len(pivots)

def divisor_test(M,q):
    """Evaluate the original sum at the proposed point."""
    D=[i for i in range(1,M+1) if M%i==0]
    assert all(M%(i*i) for i in D[1:]) and q>4*M
    def short(t):
        A=next(d for d in D if d>t)
        return pow(M//A,-1,q)
    for j in range(1,(q-1)//2):
        if j<M: x=short(j)
        elif 2*j+M<q: x=j//M+1
        else: x=short(q-2*j-2)*pow(2,-1,q)
        assert sum(min(x*d%q,-x*d%q)<=j for d in D)%2==1,(M,q,j)
    return (q-3)//2

def base(M,q):
    """Project each actual prefix without using interval endpoints."""
    v=seen=0
    h=(q-1)//2
    for y in range(1,(M*q+1)//2):
        if gcd(y,M*q)>1:continue
        v ^= 1<<(min(y%q,-y%q)-1)
        if y<(M*q-1)//2:
            assert v!=0 and v!=(1<<h)-1,(M,q,y)
            seen+=1
    assert v==0
    return seen

def lift(M,q,e):
    """Evaluate original floors directly on every candidate. No crossing formula."""
    W=M*q**(e-1)
    N=W*q
    for r in range(1,q):
        Y=range(1,(r*W+1)//2)
        if r==q-1: Y=range(1,W,2)
        B=3 if r==1 else 1 if r%2 else 2
        Y=[y for y in Y if gcd(y,N)==1]
        assert len({sum((B+t*W)*y//N for y in Y)%2 for t in range(2,2*q,2)})==2,(M,q,e,r)
    return q-1

if __name__=='__main__':
    assert __debug__
    divs=bases=pairs=lifts=terms=0
    for q in range(13,252,2):
        if not prime(q) or deficiency(q):continue
        for M in range(3,q//4+1,2):
            if any(M%(p*p)==0 for p in range(3,isqrt(M)+1)):continue
            pairs+=1
            divs+=divisor_test(M,q)
            bases+=base(M,q)
            if q<=43: lifts+=lift(M,q,2)
    for M,q,e in [(3,13,3),(3,17,3),(15,61,2)]:
        assert deficiency(q)==0
        lifts+=lift(M,q,e)
    for M,q in [(15,181),(105,431),(1155,5003)]:
        print('M, q, deficiency',M,q,deficiency(q))
        assert deficiency(q)==0
        divs+=divisor_test(M,q)
    for M,q in [(3,13),(5,23),(15,61)]:
        for P,Q in [(2,3),(4,7),(1,8),(3,16)]:
            for e in [1,2]:
                for a in [0,1,2]:
                    check(P,Q,(M*q**e)<<a)
                    terms+=1
    print('small pairs, divisor sums, proper base prefixes, lift cutoffs, recurrence checks')
    print(pairs,divs,bases,lifts,terms)
