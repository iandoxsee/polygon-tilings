"""Second implementation for the two 3q certificates. No finite-field factoring."""
from itertools import combinations
from functools import cache
from math import isqrt


def check(p, f, lists):
    assert p%24 == 17 and all(p%a for a in range(2,isqrt(p)+1))
    assert len({pow(3,i,p) for i in range(p-1)}) == p-1
    assert pow(2,f,p)==p-1 and len({pow(2,i,p) for i in range(2*f)})==2*f
    r=(p-1)//(2*f)
    mask=(1<<p)-1
    one=mask-1
    def reduce(x):
        return x^mask if x&1 else x
    def shift(x,j):
        j%=p
        return ((x<<j)&mask)^(x>>(p-j))
    def mul(x,y):
        s=0
        while y:
            s ^= shift(x,(y&-y).bit_length()-1)
            y &= y-1
        return reduce(s)
    def eta(i):
        return (1<<(i%p))^(1<<(-i%p))
    def sq(a):
        return mul(a,a)
    @cache
    def inv(x):
        u=x
        for _ in range(f-2):
            u=mul(sq(u),x)
        u=sq(u)
        assert mul(x,u)==one
        return u
    def trace(a):
        u=0
        for _ in range(f):
            u=sq(u)^a
        assert sq(u)==u
        return u
    def elim(rows):
        piv={}
        for x in rows:
            while x and (x&-x) in piv:
                x ^= piv[x&-x]
            if x:
                piv[x&-x]=x
        return len(piv)
    def perm(a,k):
        return sum((a>>i&1)<<((i*k)%p) for i in range(1,p))
    # E_3 and its translates. Independent unit digit basis.
    y=inv(one^eta(1))
    assert elim([perm(y,j) for j in range(1,p//2+1)])==p//2
    N=3*p
    I=[i for i in range(1,N,3) if i%p]
    # Signature of one sine unit of index 3 mod q, 1 mod 3, and translates.
    h=next(i for i in range(3,2*N,p) if i%6==1)
    sig=[sum((h*(i*j%N)//N%2)<<k for k,i in enumerate(I)) for j in I]
    assert elim(sig+[(1<<len(I))-1])==p-2

    # Split the fixed algebra by cutting one primitive idempotent out of it.
    base=one
    for j in range(r):
        t=mul(base,trace(eta(pow(3,j,p))))
        if t:
            base=t
    projectors=[perm(base,pow(3,j,p)) for j in range(r)]
    assert len(set(projectors))==r
    assert all(not mul(a,b) for a,b in combinations(projectors,2))
    def coord(x):
        assert sq(x)==x
        return sum((mul(x,u)!=0)<<j for j,u in enumerate(projectors))
    # Multiply (1+eta) factors modulo 8 as sparse Laurent polynomials.
    a=[1]+[0]*(p-1)
    for i in range(f):
        j=pow(2,i,p)
        a=[(a[k]+a[k-j]+a[(k+j)%p])%8 for k in range(p)]
    a[0]-=1
    assert all((t-a[0])%2==0 for t in a)
    a=[(t-a[0])//2%4 for t in a]
    b=sum((t%2)<<i for i,t in enumerate(a))
    assert trace(y)==b
    # n = (a+a^2)/2 mod 2 for the norm 1+2a
    c=[a[i]+sum(a[j]*a[i-j] for j in range(p)) for i in range(p)]
    assert all((t-c[0])%2==0 for t in c)
    n=sum(((t-c[0])//2%2)<<i for i,t in enumerate(c))
    H={0:0}
    for j in range(r):
        x,z=coord(perm(b,pow(3,j,p))),coord(perm(n,pow(3,j,p)))
        H.update({u^x:v^z for u,v in H.items()})
    assert len(H)==2**r
    def image(x,u):
        return H[x&u]^(u&H[x])
    for center,L in lists:
        labels=[pow(-2,i,p) for i in L]
        assert len(set(i*i%p for i in labels))==4
        @cache
        def edge(i,j):
            return coord(trace(inv(one^eta(i+j))))
        @cache
        def gram(i,j):
            if center is None:
                return coord(trace(eta(i+j)))
            def denom(k):
                return sq(eta(k))^(eta(k) if center==1 else one)
            t=eta(i+j)^(eta(i)^eta(j) if center==1 else 0)
            return coord(trace(mul(t,inv(mul(denom(i),denom(j))))))
        def match(fn):
            a,b0,c0,d=labels
            return fn(a,c0)^fn(b0,d),fn(a,d)^fn(b0,c0),fn(a,b0)^fn(c0,d)
        R,T,S=match(edge)
        x,y0,z=match(gram)
        target=(x^y0)|((x^z)<<r)
        # Fix the top bit of both masks to zero modulo constants.
        cols=[]
        for i in range(r-1):
            u=1<<i
            cols.extend([image(R^T,u)|(image(R,u)<<r),image(R,u)|(image(R^S,u)<<r)])
        assert elim(cols+[target])==2*r-1
        print(N,center,L,hex(H[1]),hex(target),len(cols)+1,flush=True)

if __name__=='__main__':
    assert __debug__
    print("N center exponents Hcolumn terminal augmented-rank")
    check(353,44,[(c,[0,1,2,5]) for c in (None,1,2)])
    check(641,32,[(c,[0,1,3,16] if c==1 else [0,1,2,15]) for c in (None,1,2)])
