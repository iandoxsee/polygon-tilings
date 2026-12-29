"""Supplementary checks for binary-support.md. Python 3.9+, assertions on."""
from math import gcd, prod, isqrt


def primes(n):
    ps=[]
    for p in range(2,isqrt(n)+1):
        if n%p == 0:
            ps.append(p)
            while n%p==0:
                n//=p
    return ps+[n] if n>1 else ps


def divisors(ps):
    a=[1]
    for p in ps:
        a += [p*x for x in a]
    return a


def ceiling(n):
    return 1<<(n-1).bit_length()


def symbol_limit(ps):
    return ceiling(sum((p*p-1)&-(p*p-1) for p in ps))


def possible_cuts(A,M):
    # test every interval between unit positions for a full period
    assert M>=8*A
    state=0
    cuts=[]
    count=0
    for j in range(1,A*M,2):
        if gcd(j,A)>1:
            continue
        count+=1
        y=min(j%M,(-j)%M)
        state ^= 1<<(y//2)
        if not state:
            cuts.append(j)
    assert len(cuts)==2 and cuts==[A*M//2-1,A*M-1]
    return count


def squarefree(m):
    B=ceiling(16*m)
    s=1+B//2
    # use the primitive Bth root with v^m = z^m
    def sign(j):
        h=pow(m,-1,B)*j % B
        return (s*h//B)%2
    vals=[j for j in range(1,m*B//2,2) if gcd(j,m)==1]
    assert sum(sign(j) for j in vals)%2==0
    assert sum(sign(j) for j in vals[:len(vals)//2])%2==0
    assert B//4<pow(s,-1,B)<3*B//4


def reference(n,ds,r):
    return sum(2*pow(r,-1,n//d)>n//d for a in ds for d in (a,2*a))%2


def blocks(m,second):
    ps=primes(m)
    A=prod(ps)
    T=prod(primes(m//A))
    G=A//T
    C=symbol_limit(ps) if second else ceiling(4*G//3+1)
    D=C if second else C*T
    B=max(ceiling(8*A),2*C*C)
    n=B*m
    H=n//D
    ds=divisors(ps)
    # Find an odd step whose reference bit is one.
    l=next(i for i in range(1,D,2) if reference(n,ds,1+i*H))
    if not second:
        assert l==1
    # Check direct floor counts through all aligned cutoffs, if small.
    if n<2500000:
        r=1+l*H
        offset=B*A//2
        for a in range(0,n//2,offset):
            assert sum(r*j//n for j in range(a+1,a+offset,2) if gcd(j,A)==1)%2==0
        return n
    return 0


def terms(P,Q,m,B):
    n=m*B
    ds=[n//p for p in primes(n)]
    a,b=0,1
    previous=P*P-4*Q
    for i in range(1,n+1):
        a,b=b,P*b-Q*a
        if i in ds:
            previous*=a
    a=abs(a)
    while (g:=gcd(a,previous))>1:
        a//=g
    assert isqrt(a)**2 != a


if __name__ == "__main__":
    assert __debug__
    masks=0
    lists=0
    for A in range(15,400,2):
        ps=primes(A)
        if len(ps)<2 or prod(ps)!=A:
            continue
        masks+=possible_cuts(A,ceiling(8*A))
        if A<=105:
            squarefree(A)
        for T in divisors(ps)[1:]:
            for second in [False,True]:
                lists+=int(blocks(A*T,second)>0)
    print("Unit positions in valid cutoff tests",masks)
    print("Cases with direct floor verification",lists)
    cases=[(1,2,15,256),(1,6,15,256),(1,2,225,128),(3,-2,45,128)]
    for args in cases:
        terms(*args)
    print("Direct Lucas gcd checks",cases)
