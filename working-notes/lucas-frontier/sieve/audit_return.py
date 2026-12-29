"""Exact parity checks for the returning prime projection. Python 3.10+, SymPy."""
from math import gcd
from random import Random
from sympy import divisors, primerange, isprime, factorint

def check(q,h,e,k,v):
    N=h*q**e
    n=N//v
    M=n//q
    a=1
    for p in primerange(3,h+1):
        if h%p==0:
            a*=p
    assert M%(a*q)==0 and N%n==0 and (n%2 or n%4==0)
    half=(q-1)//2
    group=range(1,q)
    inv=[0]+[pow(x,-1,q) for x in group]
    H=lambda x:int(x%q>half)
    lam=lambda x:int(pow(x%q,half,q)!=1)
    R=list(map(int,divisors(a)))
    def proj(f,x):
        return sum(f[t*x%q] for t in range(half+1,q))%2
    def const(f):
        return len(set(f[1:]))<=1
    def D(x):
        return sum(H(x*inv[w%q]) for w in R)%2
    def sign(r):
        # Direct list of real embeddings.
        return sum(r*j//n+j//n for j in J)%2
    def ref(r):
        if v!=1:
            return 0
        return sum(2*pow(r,-1,N//w)>N//w for w in divisors(a*q*(1 if n%2 else 2)))%2
    J=[j for j in range(1,k+1) if gcd(j,N)==1]
    A=[0]*q
    for j in J:
        A[j%q]^=1
    g=k//M
    l=2*k//M-g
    S=[i%q for i in range(1,g+1) if i%q]
    O=[(j-half-1)%q for j in range(1,l+1) if (2*j-1)%q]
    assert len(S)%2==(g-k//n)%2
    assert len(O)%2==(l-(2*k+n)//(2*n))%2
    f=[0];z=[0];f1=[0];z1=[0];j1=[0];j2=[0]
    for x in group:
        t=-inv[x]%q
        t+=q*(t%2)
        r=1+t*M
        s=2*r+n if n%2 else r+n//2
        L=sign(r); U=sign(s)
        f.append(L)
        z.append((L if n%2 else 0)^U)
        base=sum(t*j//q for j in J)%2
        base2=sum(2*t*j//q for j in J)%2
        f1.append((L+sum(A[i*x%q] for i in S)+base)%2)
        z1.append((L+U+base+base2+sum(A[i*x%q]+D(i*x) for i in O))%2 if n%2 else (U+base+base2+sum(A[i*x%q] for i in O))%2)
        j1.append(ref(r))
        j2.append(ref(s))
    assert const(f1) and const(z1),(q,h,e,k,v)
    # Explicit reference, retaining all terms up to constants
    if N%2 and v==1:
        DI=lambda x:sum(H(w*pow(x,-1,q)) for w in R)%2
        assert const([0]+[j1[x]^DI(x) for x in group])
        assert const([0]+[j2[x]^DI(2*x) for x in group])
    for B in [j1,j2]:
        assert const([0]+[proj(B,x) for x in group])
    lower=[0]+[proj(A,x)^lam(x) for x in group]
    if const(lower):
        assert const([0]+[proj(f,x)^((half+len(S))%2)*lam(x) for x in group])
        assert const([0]+[proj(z,x)^(len(O)%2)*lam(x) for x in group])
    return int(const(lower)),int(v>1),int(g>=q)


def example():
    P,Q,q=147,63338,101161
    assert gcd(P,Q)==1 and isprime(q) and q%72==1
    W=[0,1]
    for j in range(2,10):
        W.append((P*W[-1]-Q*W[-2])%q)
    assert all(W[1:9]) and W[9]==0
    for u in (P,Q,4*Q-P*P,P*P-Q,P*P-3*Q):
        for p in factorint(abs(u)):
            assert pow(int(p),(q-1)//2,q)==1
    # Work in Z[z]/(z^2-Pz+Q) by repeated squaring.
    def mul(a,b):
        x,y=a
        u,v=b
        return x*u-Q*y*v,x*v+y*u+P*y*v
    n=q
    z=(1,0)
    t=(0,1)
    while n:
        if n%2:
            z=mul(z,t)
        n//=2
        if n:
            t=mul(t,t)
    x,y=z
    assert y<0 and 2*x+P*y<0
    print('Index, first zero modulo q, signs:',9*q*q,9,'- -')


if __name__=='__main__':
    example()
    assert __debug__
    rng=Random(11)
    stats=[]
    for q in primerange(5,32):
        h=3 if q%4==1 else 5
        for v in (1,h,q):
            e=3 if v==q else 2
            h0=h if v==q else h*h
            N=h0*q**e
            for k in [0,1,N//2,*[rng.randrange(N//2+1) for _ in range(32)]]:
                stats.append(check(q,h0,e,k,v))
    # Include pure dyadic cofactors, with one unit per residue in a block.
    for q in [3,5,7,11,13,17]:
        for k in range(0,4*q*q,7):
            stats.append(check(q,8,2,k,2))
            stats.append(check(q,8,2,k,1))
    # Include several different primes in h.
    for q in [7,11,13]:
        for k in range(0,15*q*q//2,23):
            stats.append(check(q,15,2,k,1))
    for q in [5,7,11,13,17,19,23]:
        for v in (1,2,3,q):
            h=12*v if v!=q else 12
            e=2 if v!=q else 3
            for _ in range(15):
                stats.append(check(q,h,e,rng.randrange(h*q**e//2),v))
    print('Cases, lower law true, proper levels, starts past one period:',
          len(stats),*[sum(col) for col in zip(*stats)])
