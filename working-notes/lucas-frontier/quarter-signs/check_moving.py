"""Exact finite parts of moving.md. Run python3 check_moving.py with assertions."""
from math import isqrt, gcd

TESTS = [(81,2269,1054),(81,19441,5131),(27,109,9)]

def bit(x,l):
    assert x%l
    return int(pow(x,(l-1)//2,l)!=1)

def word(a,M,l,g):
    assert l%(4*M)==1 and all(l%i for i in range(2,isqrt(l)+1))
    assert (g*g+3*g+1)%l==0 and pow(g,M,l)==1 and pow(g,M//3,l)!=1
    k=max(0,a-1)
    N=M//3**(k+1)
    assert N>=3
    return [bit(1-pow(g,3**k*2**j,l),l) ^
            (bit(1-pow(g,3**a*2**j,l),l) if a else 0) for j in range(N)]

def rem(t,basis):
    while t and t.bit_length() in basis:t^=basis[t.bit_length()]
    return t

def works(N,F,K,r):
    # Seek forced invariance under the subgroup of order three.
    basis={N:(1<<N)-1}
    for j in range(K):
        if j==r:continue
        for f in F:
            t=rem(sum(f[(i+j)%len(f)]<<i for i in range(N)),basis)
            if t:basis[t.bit_length()]=t
    return all(rem((1^(1<<(N//3)))<<i,basis)==0 for i in range(2*N//3))

def fib(n,l):
    x,y=0,1
    for _ in range(n):x,y=y,(x+y)%l
    return x

def factors(m):
    return [p for p in range(2,m+1) if m%p==0 and all(p%j for j in range(2,isqrt(p)+1))]

def direct(a,M,l,g,f):
    # Compare with the cyclotomic product of Fibonacci U-values.
    N=len(f)
    lookup={u:i for i in range(N) for u in (pow(2,i,3*N),-pow(2,i,3*N)%(3*N))}
    assert len(lookup)==2*N
    for m in range(2,101):
        if m%3==0 or m*3**a<=2:continue
        n=m*3**a
        ps=factors(n)
        b=0
        for mask in range(1<<len(ps)):
            t=n
            for j,p in enumerate(ps):
                if mask>>j&1:t//=p
            b^=bit(fib(t,l),l)
        c=0
        for t in range(1,m+1):
            if m%t==0 and all(t%(p*p) for p in ps):c^=f[lookup[(m//t)%(3*N)]]
        assert b==c

if __name__=='__main__':
    assert __debug__
    assert 109*2269*19441==4808167561
    for a in range(4):
        F=[]
        for M,l,g in TESTS:
            if M//3**max(0,a-1)<9:continue
            f=word(a,M,l,g)
            direct(a,M,l,g,f)
            F.append(f)
        N=len(F[0])
        K0=next(K for K in range(1,N+1) if works(N,F,K,-1))
        K1=next(K for K in range(1,N+1) if all(works(N,F,K,r) for r in range(K)))
        assert (K0,K1)==[(9,12),(9,12),(3,5),(2,3)][a]
        print('a, N, lengths:',a,N,K0,K1,'words:',*(''.join(map(str,f)) for f in F))
        if a<2:
            f=F[1]
            assert TESTS[1][1]%8==1
            assert all(any(f[(j+i)%N]!=f[(j+i-1)%N] for i in range(K0)) for j in range(N))
    print('All assertions passed')
