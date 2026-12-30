"""Certify absence for all smaller primes simultaneously by a sparse affine test.
Python 3.9+ and SymPy. Ian Doxsee used Astra 6.3 extensively.
"""
from sympy import primerange,primitive_root
import sys
from collections import Counter

def divide(a,b):
    c=0
    while a.bit_length()>=b.bit_length():
        k=a.bit_length()-b.bit_length()
        a ^= b<<k
        c |= 1<<k
    return c,a

def mul(a,b):
    p=0
    while a:
        c=a&-a
        p ^= b<<(c.bit_length()-1)
        a ^= c
    return p

def bezout(a,b):
    u,v=1,0
    while b:
        t,r=divide(a,b)
        a,b=b,r
        u,v=v,u^mul(t,v)
    return a,u

def verify(q):
    h=q//2
    g=primitive_root(q)
    H=(1<<h)-1
    W=R=0
    x=1
    labels=[]
    for i in range(h):
        b=min(x,q-x)%2
        W|=b<<i
        R|=b<<(-i%h)
        labels.append(x)
        x=x*g%q
    G,S=bezout(W,H)
    deg=G.bit_length()-1
    A,rem=divide(R,G)
    if rem:
        return 'gcd',deg
    B,rem=divide(H,G)
    assert not rem
    Y=divide(mul(A,S),H)[1]
    assert not divide(mul(W,Y)^R,H)[1]
    coeff=[0]*q
    for i,x in enumerate(labels):
        j=(-i)%h
        a=(Y>>j&1) | 2
        for k in range(min(deg,j+1)):
            a|=((B>>(j-k))&1)<<(k+2)
        coeff[x]=coeff[-x]=a
    assert all(coeff[1:])
    diff=[coeff[i]^coeff[i-1] for i in range(q)]
    # Each disjoint block producing the constant row one costs one hit.
    for d in range(1,h+1):
        basis={}
        cost=0
        for i in range(q):
            v=diff[i]^diff[i-d]
            while v>1:
                k=v.bit_length()
                if k not in basis:
                    basis[k]=v
                    break
                v^=basis[k]
            if v==1:
                cost+=1
                basis={}
                if cost>8:break
        if cost<=8:
            return 'inconclusive',deg
    return 'affine',deg

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    stop=int(sys.argv[1]) if len(sys.argv)>1 else 15001
    C=Counter()
    for q in primerange(313,stop+1):
        result,d=verify(q)
        C[result]+=1
        if result=='inconclusive':print('inconclusive',q,d,flush=True)
    print(313,stop,dict(C))
