"""Check the example n=299 of short-kernel.md."""
from math import gcd, isqrt
from functools import lru_cache
def trace_poly(n):
    traces=[0,2]
    for _ in range(2,n//2+1):traces.append((traces[-1]<<1)^traces[-2])
    f=1
    for t in traces:f^=t
    for a in range(3,n,2):
        if n%a==0:
            g=trace_poly(a)
            q=0
            while f:
                k=f.bit_length()-g.bit_length()
                assert k>=0
                q^=1<<k;f^=g<<k
            f=q
    return f

def primes(n):
    return [i for i in range(3,n+1,2) if n%i==0 and all(i%u for u in range(3,isqrt(i)+1,2))]


def check(n):
    ps=primes(n)
    if n%2==0:
        raise ValueError("expected odd squarefree composite n>=21")
    q=ps[-1]

    ids=[i for i in range(1,n//2+1) if gcd(n,i)==1]
    d=len(ids)
    def ix(i):return min(i%n,-i%n)
    f2=len({ix(pow(2,i,n)) for i in range(d)})
    F=trace_poly(n)
    assert F.bit_length()==d+1
    E=[0,2]
    for i in range(2,n//2+1):
        t=(E[-1]<<1)^E[-2]
        if t>>d:t^=F
        E.append(t)
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            a<<=1
            if a>>d:a^=F
            b>>=1
        return v
    def sq(x):return mul(x,x)
    @lru_cache(None)
    def inv(x):
        if not x:raise ValueError
        a=x
        for _ in range(f2-2):a=mul(sq(a),x)
        if mul(x,sq(a))!=1:raise ValueError
        return sq(a)

    def signs(fn):return sum(int(fn(j))<<k for k,j in enumerate(ids))
    units=[]
    for f in range(3,n+1,2):
        if n%f:continue
        v=0
        for r in range(1,f,2):
            x=E[ix((n//f)*r*((n+1)//2))]
            if r>1 and gcd(r,f)==1:units.append((mul(v,inv(x)),signs(lambda j:(r*j//f-j//f)%2)))
            v^=x
    units.append((1,0))  # 2-eta_1, a unit at composite conductor
    for f in range(3,n,2):
        if n%f or f in ps:continue
        i,j=ix(((n//f)+1)*((n+1)//2)),ix(((n//f)-1)*((n+1)//2))
        units.append((mul(E[j],inv(E[i]^E[j])),signs(lambda h:ix(i*h)>ix(j*h))))
    allbits=(1<<d)-1
    # Combined digit and signature rank, with -1 included
    def rank(rows):
        base={}
        for a in rows:
            while a and (i:=a.bit_length()) in base:a^=base[i]
            if a:base[a.bit_length()]=a
        return len(base)
    units.append((1,allbits))

    return d, f2, rank(a for a,b in units), rank(a|(b<<d) for a,b in units)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    d,order,digits,joint=check(299)
    assert (d,order,digits,joint)==(132,132,130,132)
    k=d-digits
    assert 299>48*2**k
    print("n=299, d=132, order=132, digit rank=130, joint rank=132")
