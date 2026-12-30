"""Symbolic checks for the shallow quartet. Run alongside audit_one_unit.py."""
from itertools import combinations_with_replacement, combinations
from math import isqrt
from audit_one_unit import Q, eq, one, z
x = Q(2)


def identities(k):
    m = 2**k
    E = [z,x]
    while len(E)<=3*m:
        E.append(x*E[-1]+E[-2])
    a,b,c,f = (E[i] for i in (m-1,m,m+1,3*m))
    R,T,S = (a+b)*(f+c), (a+c)*(f+b), a+b+c+f
    Dr = b*(a+b).inv()+c*(f+c).inv()
    Dt = c*(a+c).inv()+b*(f+b).inv()
    unit = sum(E[1:m+1],one)
    lam = b.inv().sq()+b*(x*unit).inv()
    A = [E[2**i].inv() for i in range(k+2)]
    g = sum(A[:-1],z)
    h = A[0]+A[-1]+sum((s*t for s,t in combinations(A[:-1],2)),z)
    Y = x*b*(g+h)
    eq(g.sq()+g,lam*Dr)
    eq(h.sq()+h,lam*Dt)
    eq(Y.sq()+S*Y,(lam+g)*R+(lam+h)*T)
    eq(Y, x*b*sum((s*t for s,t in combinations_with_replacement(A[:-1],2)),z))


def correction_count(k):
    m = 2**k
    p = (6*m+1)//7
    total = 0
    for i,j in combinations_with_replacement(range(k),2):
        n = m+1-2**i-2**j
        delta = n-p
        if delta>=0 and delta%2==0 and not ((delta//2)&~n):
            total += 1
    assert total%2==0


def test_prime(p):
    for k in range(1,p.bit_length()+1):
        m = 2**k
        assert all(m*t%p not in (1,p-1) for t in (1,2,4)), (p,m)
        n = [m+1-2**i-2**j for i,j in combinations_with_replacement(range(k),2)]
        bit = sum(j.bit_count()==1 for j in n)
        bit += sum(j>=p and (j-p)%2==0 and not (((j-p)//2)&~j) for j in n)
        bit += sum(min(pow(2,-i-1,p),-pow(2,-i-1,p)%p) for i in range(k+1))
        if bit%2:
            return m
    raise AssertionError(p)


if __name__=='__main__':
    for k in range(1,8):
        identities(k)
    for k in range(6,121,3):
        correction_count(k)
    print('Rational identities through k=7 and correction counts through k=120 passed')
    for p in range(17,5000,2):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):
            continue
        test_prime(p)
    print('Trace contradiction at every prime from 17 through 4999')
