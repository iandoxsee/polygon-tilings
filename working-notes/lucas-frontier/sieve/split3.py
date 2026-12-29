"""Exact two-convolution reduction at modulus 3s, checked against four floors.
Polynomials over F2 are integers with coefficient i in bit i.
"""
from math import gcd
from pair_span import prime,system

def mul(a,b):
    p=0
    while a:
        z=a&-a
        p^=b<<(z.bit_length()-1)
        a^=z
    return p

def divide(a,b):
    assert b
    q=0
    while a.bit_length()>=b.bit_length():
        k=a.bit_length()-b.bit_length()
        a^=b<<k
        q^=1<<k
    return q,a

def bezout(a,b):
    x,y,u,v=1,0,0,1
    while b:
        q,r=divide(a,b)
        a,b,x,y,u,v=b,r,u,v,x^mul(q,u),y^mul(q,v)
    return a,x,y

def parity(t):
    return t.bit_count()%2

def setup(s,b):
    n=s-1
    g=next(i for i in range(2,s) if len({pow(i,j,s) for j in range(n)})==n)
    U=[pow(g,j,s) for j in range(n)]
    def f(y):return y%s%2
    def F(i,y):return ((s*i+3*y)%(3*s))%2
    def K(y):return int(not s<3*(y%s)<2*s)
    def pack(values):return sum(int(x)<<i for i,x in enumerate(values))
    def samples(h):return pack(h(u) for u in U)
    T=1<<n|1
    A=mul(3,samples(K))  # multiply by 1+t to kill constants
    B=samples(lambda u:K(u+b))
    D,e,w=bezout(A,B)
    D,h,_=bezout(D,T)
    e,w=mul(e,h),mul(w,h)
    M,r=divide(T,D)
    assert not r and divide(mul(e,A)^mul(w,B),T)[1]==divide(D,T)[1]
    def base(y,k):
        return f((k-1)*y+b)^F(1,k*y)^F(1,y)^f(b)
    def other(y,k):
        return F(1,(k-1)*y+b)^F(2,k*y)^F(1,y)^f(b)
    def lower(y,k):
        return f(3*((k-1)*y+b))^f(3*k*y)^f(3*y)^f(3*b)
    missing=U.index(s-1)
    def column(y):
        return (samples(lambda k:lower(y,k)),samples(lambda k:base(y,k)),
                samples(lambda t:0 if t==s-1 else base(y,1+t)^other(y,1+t)),
                base(y,1)^other(y,1),int(s%3==2))
    def target(t):
        def level(i,k):return t[3*s,(s*pow(s,-1,3)*i+3*pow(3,-1,s)*k)%(3*s)]
        def delta(k):return level(1,k)^level(2,k)
        return (samples(lambda k:t[s,k]),samples(lambda k:level(1,k)),
                samples(lambda u:0 if u==s-1 else delta(1+u)),delta(1),t[3,2])
    def residual(c):
        low,P,Q,zero,L=c
        P=mul(3,P)
        Q^=(parity(Q)^(parity(B)*L))<<missing
        z,_=divide(mul(e,P)^mul(w,Q),D)
        z=divide(z,M)[1]
        if parity(M) and parity(z)!=L:
            z^=M
        p=divide(P^mul(z,A),T)[1]
        q=Q^divide(mul(z,B),T)[1]
        return low|(p<<n)|(q<<(2*n))|((zero^K(b)*L)<<(3*n))|((L^parity(z))<<(3*n+1))
    cols=[residual(column(y)) for y in U]
    return cols,lambda t: residual(target(t)),D.bit_length()-1-parity(M)

def echelon(cols):
    B={}
    def reduce(v):
        while v and v.bit_length() in B:v^=B[v.bit_length()]
        return v
    for c in cols:
        v=reduce(c)
        if v:B[v.bit_length()]=v
    return len(B),lambda t:reduce(t)==0

def audit(s):
    m=3*s
    U,R,C,T=system(3,s)
    targets=[]
    for i in range(len(C)):
        t={r:(v>>i)&1 for r,v in zip(R,T)}
        t[3,1]=t[s,1]=t[m,1]=0
        targets.append((t,sum(t[r]<<j for j,r in enumerate(R))))
    hits=0
    for b in range(s):
        a=3*b
        before,check=echelon(sum(((((u-1)*j+a)//d+u*j//d+j//d+a//d)%2)<<q
                                 for q,(d,u) in enumerate(R)) for j in U)
        cols,image,free=setup(s,b)
        after,ok=echelon(cols)
        assert len(U)-before==s-1-after+free,(s,b,before,after,free)
        for t,x in targets:
            r=ok(image(t))
            assert r==check(x),(s,b,t)
            hits+=r
    return s*len(targets),hits

if __name__=='__main__':
    tests=hits=0
    for s in range(5,80,2):
        if prime(s):
            n,h=audit(s)
            tests+=n
            hits+=h
            if h:print('surviving labels',s,h)
    print('All nullities and',tests,'memberships agree, survivors:',hits)
