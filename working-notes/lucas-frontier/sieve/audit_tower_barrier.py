"""Diagnostic only. Tests simultaneous Jacobi checks at H=3, j=2.
No primality or factorization of the large Lucas values is used.
"""
from math import gcd
def uv(P,Q,n):
    if n==0: return 0,2
    u,v=uv(P,Q,n//2)
    w=u*v; x=v*v-2*Q**(n//2)
    if n%2:return (P*w+x)//2, ((P*P-4*Q)*w+P*x)//2
    return w,x
def B(P,Q,u):
    a,b=uv(P,Q,u)
    return {1:a,2:b,3:b*b-Q**u,6:b*b-3*Q**u}
def jac(a,b):
    assert b>0 and b%2
    a%=b
    s=1
    while a:
        while not a%2:
            a//=2
            if b%8 in (3,5):s=-s
        if a%4==b%4==3:s=-s
        a,b=b%a,a
    return s if b==1 else 0
def check(P,Q,q):
    assert q%24==1
    b,c,d=(B(P,Q,i) for i in (1,q,q*q))
    A={i:c[i]//b[i] for i in b}
    T={i:d[i]//c[i] for i in b}
    assert all(c[i]==A[i]*b[i] and d[i]==T[i]*c[i] for i in b)
    Z=T[3]
    print('P,Q,q:',P,Q,q,'Z bits',abs(Z).bit_length(),'positive',Z>0)
    assert all(t%8==1 and t>0 for t in T.values())
    assert all(t>0 for t in A.values())
    from sympy import factorint
    for i in b:
        for value in uv(P,Q,i):
            for prime in factorint(abs(value)):
                if prime == 2:
                    assert Z%8 == 1
                else:
                    assert pow(Z,(int(prime)-1)//2,int(prime))==1
    for i in A:
        assert A[i]%2
        assert gcd(A[i],Z)==1
        assert (Z-(q if i==3 else 1)*Q**(q*(q-1)))%A[i]==0
        assert jac(Z,A[i])==jac(A[i],Z)==1
        if i!=3:
            assert jac(Z,T[i])==jac(T[i],Z)==1
if __name__=='__main__':
    check(1,-8,73)
    check(151,22800,73)
