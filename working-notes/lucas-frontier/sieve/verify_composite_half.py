"""Independent normal-basis check of quartets from composite_half.txt.
Ian Doxsee used Astra 6.3 extensively. Requires Python 3.10+."""
from pathlib import Path
from math import gcd
from functools import cache
import ast

def verify(p,q,h,quartets):
    n=p*q
    assert 3<=p<q and all(t%i for t in (p,q) for i in range(2,t))
    def fold(i):return min(i%n,-i%n)
    d=(p-1)*(q-1)//2
    U=[fold(pow(2,i,n)) for i in range(d)]
    assert len(set(U))==d and h in (1,2) and d%h==0
    one=(1<<d)-1
    @cache
    def eta(j):
        # Expand nonprimitive powers by summing all primitive CRT lifts.
        a,b=j%p,j%q
        if a==b==0:return 0
        return sum(1<<i for i,t in enumerate(U)
                   if any((not a or (t-s*j)%p==0) and (not b or (t-s*j)%q==0)
                          for s in [1,-1]))
    def rot(x,k):
        k%=d
        return ((x<<k)&one)|(x>>(d-k))
    def bits(x):
        while x:
            v=x&-x;yield v.bit_length()-1;x^=v
    F=[eta(1+j)^eta(1-j) for j in U]
    def mul(x,y):
        z=0
        for i in bits(x):
            w=0
            for j in bits(rot(y,-i)):w^=F[j]
            z^=rot(w,i)
        return z
    @cache
    def inv(x):
        # Multiply all the conjugates except the zeroth by a recursion.
        def product(k):
            if k==1:return x
            y=product(k//2)
            y=mul(y,rot(y,k//2))
            if k%2:y=mul(y,rot(x,k-1))
            return y
        r=rot(product(d-1),1)
        assert mul(r,x)==one
        return r
    def solve(x):
        z=x;i=1
        while i<d:z^=z<<i;i*=2
        z&=one
        assert z^rot(z,1)==x
        return z
    # Sign vectors paired with digits, using only real traces as units.
    M={}
    def reduce(s,y):
        while s and (a:=s&-s) in M:
            b,c=M[a];s^=b;y^=c
        return s,y
    for k in (1,p,q):
        W=inv(eta(k))
        W=rot(W,1)
        r=sum(1<<i for i,t in enumerate(U) if 4*fold(t*k)>n)
        for j in range(d):
            s,y=reduce(rot(r,-j),rot(W,j))
            if s:M[s&-s]=s,y
    rows=[]
    for i in range(d):
        z,v=reduce((1<<i)^(1<<((i+h)%d)),0)
        assert not z
        rows.append(v)
    # Evaluate trace via precomputed Gram columns.
    G=[u.bit_count()%2 for u in F]
    def dual(x):
        w=0
        for i in bits(x):
            w^=rot(sum(a<<j for j,a in enumerate(G)),i)
        return w
    def delta(x):
        a=dual(x)
        return [(a&v).bit_count()%2 for v in rows]
    stride=(p-1)//2
    want=delta(eta(2)^eta(2*U[stride]))
    for i in (0,*sorted(U)):
        s=[int(j<=i)^int(fold(j*U[stride])<=i) for j in U]
        assert any((s[j]^s[(j+h)%d])!=want[j] for j in range(d))
    for (z,sh),quad in zip([(0,0),(2,0),(-1,0),(1,0),(0,1),(-1,1),(1,1)],quartets,strict=True):
        assert len({min(i%q,-i%q) for i in quad})==4
        assert all(i in U[::gcd(h*stride*(2 if h==1 or stride%2 else 1),d)] for i in quad)
        def least(y):
            a,b,k,f=(fold(y*i) for i in quad)
            t=1
            for x in (a,b,k,f):
                if (z==1 and 6*x<n) or (z==-1 and 3*x>n):t*=-1
            r=t*(b-a)*(k-f);u=t*(k-a)*(b-f)
            return (0,r,u).index(min(0,r,u))
        labels=list(map(least,U))
        assert all(set(labels[i::h])=={0,1,2} for i in range(h))
        V=[eta(t) if not z else inv(eta(t)^(one if z%2 else 0)) for t in quad]
        a,b,k,f=V
        R=mul(a^b,f^k);T=mul(a^k,f^b)
        S=a^b^k^f
        if sh:
            assert S
            e=solve(S)
            w=inv(rot(e,1)^one)
            R=mul(R,w);T=mul(T,w)
        if R.bit_count()%2 or T.bit_count()%2:continue
        I,J=solve(R),solve(T)
        # Direct digits on u, r, t via signed trace difference formulas.
        a,b,k,f=map(eta,quad)
        u=0
        if z in (1,-1):
            for v in (a,b,k,f):
                r=one^v
                u^=mul(r^(rot(v,1) if z==1 else 0),inv(rot(r,1)))
        def D(x,y):return mul(y,inv(x^y))
        Dr=u^D(a,b)^D(f,k)
        Dt=u^D(a,k)^D(f,b)
        x=R^T^mul(rot(I,1),Dr)^mul(rot(J,1),Dt)
        g=delta(x)
        # A nonzero change between two embeddings with least root zero.
        for c in range(h):
            s=0;seen=set()
            for i in range(c,d,h):
                if labels[i]==0:seen.add(s)
                s^=g[i]
            if len(seen)==2:break
        else:raise ValueError('No discrepancy')
    print('verified',n)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    lines=Path(__file__).with_name('composite_half.txt').read_text().splitlines()
    for p,q in [(3,23),(5,19),(5,23),(5,47),(7,59),(11,47),(5,131),(7,131)]:
        header=lines.pop(0).split()
        assert int(header[0])==p*q
        del lines[:2]
        quads=[ast.literal_eval(t[t.index('('):t.index(')')+1]) for t in lines[:7]]
        del lines[:7]
        verify(p,q,int(header[-1]),quads)
    assert not lines
