"""Exact finite verification for the deletion argument. Requires Python 3 and SymPy.
Ian Doxsee used Astra 6.3 extensively in this research.
"""
from itertools import product
from math import gcd, isqrt
from sympy import primerange, primitive_root, factorint
from audit_common_quarter import factors

def fold(w,n):
    mask=(1<<n)-1
    while w>>n:
        w=(w&mask)^(w>>n)
    return w

def data(p):
    n=(p-1)//2
    g=int(primitive_root(p))
    x=1
    quarter=word=0
    logs={}
    for i in range(n):
        logs[x]=logs[p-x]=i
        if p<4*x<3*p:
            quarter |= 1<<((-i)%n)
        y=x*g%p
        word |= ((x^y)&1)<<i
        x=y
    assert len(logs)==p-1
    w=0
    while quarter:
        r=quarter&-quarter
        w^=word<<(r.bit_length()-1)
        quarter-=r
    return n,logs,fold(w^(w<<logs[2]),n)

def detects(p,row,R):
    n,logs,w=row
    for r in R:
        if r==p:continue
        w=fold(w^(w<<logs[r%p]),n)
        if not w:break
    return bool(w)

def peel(B,T):
    R=set(primerange(3,B+1))
    cache={}
    for p in sorted(R,reverse=True):
        row=data(p)
        if detects(p,row,R|T):R.remove(p)
        else:cache[p]=row
    print('After first pass',len(R))
    while True:
        Y={p for p in R if not detects(p,cache[p],R|T)}
        if Y==R:return sorted(Y),cache
        R=Y
        print('After pruning',len(R))

def cap(p,T):
    a=1
    for r in T-{p}:
        while pow(r,p-1,p**(a+1))==1:a+=1
    return a

def test(m,T):
    shifts=[1,2]
    for l in T:
        if m%l:shifts += [b*l for b in shifts]
    J=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    for u in range(3,2*m,2):
        if gcd(u,m)==1:
            for x in range(1,m):
                if sum(u*x*s*j//m-x*s*j//m for j in J for s in shifts)%2:return True
    return False

def leftover(B,d):
    T=set(factorint(d))
    L,cache=peel(B,T)
    print('Stable set',L)
    count=0
    for bits in product([0,1],repeat=len(L)):
        R={p for p,b in zip(L,bits) if b}
        if any(detects(p,cache[p],R|T) for p in R):continue
        vals=[1]
        for p in R:
            vals=[v*p**a for v in vals for a in range(1,cap(p,R|T)+1)]
        for m in vals:
            count+=1
            if not test(m,T):yield m
    print('Odd parts checked',count)

def crosscheck():
    # Compare convolution and the original floor sums, allowing for
    # a common rotation from reversing all multiplier shifts.
    for p in primerange(3,120):
        n,logs,w=data(p)
        g=int(primitive_root(p))
        u=g if g%2 else g+p
        for multipliers in [[],[3],[5],[3,5],[3,5,7]]:
            if p in multipliers:continue
            shifts=[1,2]
            for r in multipliers:shifts += [y*r for y in shifts]
            expected=any(sum(j*x*s*u//p-j*x*s//p for s in shifts
                             for j in range(p//4+1,n+1))%2 for x in range(1,p))
            assert detects(p,(n,logs,w),multipliers)==expected

def direct(P,Q,n):
    U=[0,1]
    for _ in range(2,n+1):U.append(P*U[-1]-Q*U[-2])
    w=abs(U[n])
    assert w
    for z in [P*P-4*Q]+[U[n//p] for p in factors(n)]:
        while (g:=gcd(w,z))>1:w//=g
    assert isqrt(w)**2!=w
    return w

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    crosscheck()
    odd=sorted(leftover(10000,3))
    assert odd==[1,3,5]
    print('Sign misses',odd)
    for P,Q in [(4,3),(2,-3),(10,3)]:
        print((P,Q),[(n,direct(P,Q,n)) for n in [16,20,24,32,40,48,80,160]])
