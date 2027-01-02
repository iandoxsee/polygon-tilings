"""Rank of the available terminal vectors, before any real sign test."""
from math import gcd

def check():
    n=5*29*113
    f=14
    assert n==2**f+1
    def fold(i):return min(i%n,-i%n)
    I=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    assert next(i for i in range(1,f+1) if fold(2**i)==1)==f
    seen=set()
    O=[]
    for i in I:
        if i in seen:continue
        O.append([fold(i<<j) for j in range(f)])
        seen.update(O[-1])
    assert seen==set(I)
    valid=lambda i:all(folded(i,n//p) not in (1,2) for p in (5,29,113))
    def folded(i,m):return min(i%m,-i%m)
    parts=[[j for j in o if valid(j)] for o in O]
    # Construct a field by finding a polynomial with a full nonzero power cycle.
    k=1<<f
    for poly in range(k+1,2*k,2):
        xs=[]
        x=1
        for i in range(k-1):
            xs.append(x)
            x <<=1
            if x>=k:x^=poly
            if x==1:break
        if x==1 and len(xs)==k-1:break
    assert set(xs)==set(range(1,k))
    log=[0]*k
    for a,x in enumerate(xs):log[x]=a
    xs*=2
    def mul(a,b):
        return xs[log[a]+log[b]] if a and b else 0
    def inv(x):
        assert x
        return xs[k-1-log[x]]
    for t in range(2,k):
        b=[0,t]
        for i in range(2,n+2):b.append(mul(t,b[-1])^b[-2])
        if b[n]==0 and b[n+1]==t and len(set(b[:n//2+1]))==n//2+1:break
    assert b[n]==0 and b[n+1]==t and len(set(b[:n//2+1]))==n//2+1
    def tr(x):
        a=0
        for _ in range(f):a=mul(a,a)^x
        assert a in (0,1)
        return a
    traces=[tr(x) for x in range(k)]
    print('N f r blocked polynomial eta',n,f,len(O),len(I)-sum(map(len,parts)),poly,t)
    def rank(rows):
        piv={}
        for x in rows:
            while x and x.bit_length() in piv:x^=piv[x.bit_length()]
            if x:piv[x.bit_length()]=x
        return len(piv)
    for c in (None,0,1):
        x=[0]*n
        for i in I:
            x[i]=x[n-i]=b[i] if c is None else inv(b[i]^c)
        cols=[0]*n
        for o in O:
            i=o[0]
            a=x[i]^x[2*i%n]
            row=[traces[mul(a,u)] for u in range(k)]
            for j in I:cols[j]=(cols[j]<<1)|row[x[(i*j)%n]]
        def span(groups):
            return rank(cols[j]^cols[o[0]] for o in groups for j in o)
        print('center unrestricted available',c,span(O),span(parts))
if __name__=='__main__':check()
