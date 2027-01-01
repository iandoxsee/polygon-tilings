"""Finite checks for d15.md (Python 3.10+)."""
from math import gcd,lcm,isqrt
from functools import cache

def primes(n):
    return [p for p in range(7,n+1,2) if all(p%d for d in range(2,isqrt(p)+1))]
@cache
def order25(p):
    x,k=25%p,1
    while x!=1:x=x*25%p;k+=1
    return k
def index(p,others):
    d=order25(p)
    return (p-1)//d*gcd(d,lcm(*(order25(q) for q in others)))
def reduced(w,pivots):
    while w:
        b=w.bit_length()
        if b not in pivots:break
        w^=pivots[b]
    return w
@cache
def local(p,h):
    assert (p-1)%h==0 and h%2==0
    if p-5<3*(h-2)+1:return False
    for g in range(2,p):
        powers=[pow(g,j,p) for j in range(p-1)]
        if len(set(powers))==p-1:break
    log={a:j%h for j,a in enumerate(powers)}
    pivots={}
    parity={}
    for y in range(p):
        A=(y,2*y-3,y-3)
        B=(1,y-1,y-2)
        if any(t%p==0 for t in A+B):continue
        row=small=0
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                k=(log[a%p]-log[b%p])%h
                row|=1<<((3*i+j)*h+k)
                small|=1<<(2*(3*i+j)+k%2)
        for w,d in [(row,pivots),(small,parity)]:
            v=reduced(w,d)
            if v:d[v.bit_length()]=v
    # Middle column, first row. The remaining coordinates x/(x-1)
    # range freely since the map is a projective bijection.
    for k in range(h-2):
        if reduced(5<<(h+k),pivots):return False
    return reduced(63*64**2,parity)==0

def detect(m,extra=None):
    factors=(1,2,3,5,6,10,15,30)
    if extra is not None:factors+=tuple(t*extra for t in factors)
    pos=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    seen={}
    for a in range(1,m):
        bit=sum(2*a*t*j//m for t in factors for j in pos)%2
        if seen.setdefault(gcd(a,m),bit)!=bit:return True
    return False

if __name__=='__main__':
    assert __debug__
    ps=primes(2000)
    solutions=[]
    for mask in range(1,8192):
        A=lambda i: mask>>(i%13)&1
        if all(A(2*t+1)==A(t)^A(t+1) for t in range(13)):
            assert A(1)^A(5)!=A(4)^A(20)
            solutions.append("".join(str(A(i)) for i in range(13)))
    assert solutions==["0011001100110"]
    ok=[p for p in ps if local(p,index(p,()))]
    print("prime seeds", len(ok),len(ps))
    assert len(ok)==288
    pairs=[(p,q) for p in ps if p<=500 for q in ps if q<p]
    count=sum(local(p,index(p,(q,))) or local(q,index(q,(p,))) for p,q in pairs)
    print("two-prime seeds",count,len(pairs))
    assert count==3896
    residual=[(p,q) for p,q in pairs if not local(p,index(p,(q,))) and not local(q,index(q,(p,)))]
    assert all(detect(p,q) or detect(q,p) for p,q in residual)
    print("All",len(residual),"residual two-prime supports detected by projection")
    misses=[m for m in range(7,3001,2) if gcd(m,15)==1 and not detect(m)]
    print("direct misses",misses)
    assert not misses
