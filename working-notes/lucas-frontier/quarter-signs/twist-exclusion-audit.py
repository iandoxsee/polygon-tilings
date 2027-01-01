"""Odd-model audit for the contracted 607 test. Adapted from ../sieve/twelve.py."""
from math import gcd,isqrt,prod
from functools import cache
from random import Random
from sys import argv


class Elimination:
    def __init__(self, rows=()):
        self.pivots = {}
        self.kernel = []
        for x in rows:
            self.add(x)

    def reduce(self,x):
        z = 0
        while x:
            i = x.bit_length()
            if i not in self.pivots:
                break
            a,b = self.pivots[i]
            x ^= a
            z ^= b
        return x,z

    def add(self,x,z=0):
        a,b = self.reduce(x)
        if a:
            self.pivots[a.bit_length()] = a,z^b
        elif b != z:
            self.kernel.append(b^z)

    def solve(self,x):
        a,b = self.reduce(x)
        return None if a else b

    def __len__(self):
        return len(self.pivots)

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


def audit(p,Q,r,b0,l):
    ps=primes(p)
    ids=[j for j in range(1,p//2+1) if gcd(j,p)==1]
    d=len(ids)
    def idx(n):
        i=n%p
        return min(i,p-i)
    def action(q,h):
        return next(j for j in range(1,p) if gcd(j,p)==1 and (j-1)%(p//q)==0 and len({pow(j,u,q) for u in range(q-1)})==h)
    gamma=action(Q,r)
    tau=gamma
    assert p==prod(ps) and r%2==1
    g=r-1
    mask=(1<<d)-1
    lookup={j:1<<i for i,j in enumerate(ids)}
    def signbit(i):return lookup[i]
    def signs(stop):return sum(signbit(j) for j in lookup if stop(j))
    f=trace_poly(p)
    E=[0,2]
    for i in range(2,p//2+1):
        a=(E[-1]<<1)^E[-2]
        E.append(a if a<=mask else a^f)

    def mul(x,y):
        a = 0
        while y:
            if y & 1:
                a ^= x
            y >>= 1
            x <<= 1
            if x > mask:
                x ^= f
        return a

    @cache
    def inv(x):
        u,v,a,b = x,f,1,0
        while u:
            if u==1:
                assert mul(a,x)==1
                return a
            if u.bit_length()<v.bit_length():
                u,v,a,b = v,u,b,a
            k = u.bit_length()-v.bit_length()
            u ^= v<<k
            a ^= b<<k
        raise ZeroDivisionError

    def times(*values):
        x = 1
        for y in values:
            x = mul(x,y)
        return x

    def transform(z):
        cols = [1]
        for _ in range(d-1):
            cols.append(mul(z,cols[-1]))
        def apply(x):
            y = 0
            while x:
                j = x.bit_length()-1
                y ^= cols[j]
                x ^= 1<<j
            return y
        return apply

    sq = transform(E[2])
    root = transform(E[p//2])
    assert all(sq(root(1<<i))==1<<i for i in range(d))
    art = Elimination()
    for i in range(d):
        a = 1<<i
        art.add(sq(a)^a,a)
    bits = art.kernel
    assert bits[0]==1 and len(art)+len(bits)==d

    # Arithmetic modulo 4 on the two coordinates of a lift.
    def add(X,Y):
        x,A = X
        y,B = Y
        return x^y,A^B^mul(x,y)

    def neg(X):
        return X[0],X[1]^sq(X[0])

    def sub(X,Y):
        return add(X,neg(Y))

    def product(values):
        x,A = 1,0
        for y,B in values:
            x,A = mul(x,y),mul(sq(x),B)^mul(sq(y),A)
        return x,A

    def inverse(X):
        x,A = X
        z = inv(x)
        return z,mul(A,sq(sq(z)))

    def L(X):
        x,A = X
        return mul(A,sq(inv(x)))

    def eta(i):
        return E[idx(i)],1

    one = (1,0)
    # Compute norm columns from the odd model in the trace power basis.
    g=100
    seq=[idx(2**j) for j in range(303)]
    N=Elimination()
    for i,j in enumerate(seq):N.add(E[j],1<<i)
    assert len(N)==d
    s=mask//7
    def total(v):
        a=0
        for u in v:a^=u
        return a
    def tr(a):return sum((((a>>i)&s).bit_count()%2)<<i for i in range(3))
    def rot(x,i):return ((x<<i)&mask)^(x>>(d-i))
    inds=list(range(0,303,3))+list(range(1,303,3))
    labels=[eta(seq[j]) for j in inds]
    branch=labels[-1]
    B=product(sub(branch,e) for e in labels[:-1])
    roots=[product([B,inverse(sub(e,branch))]) for e in labels[:-1]]
    for op in (add,sub):
        assert not L(product(op(one,e) for e in labels))
    def make_col(z):
        x=mul(B[0],inv(z^branch[0]))
        v,u=1,0
        for e,_ in roots:
            u=mul(u,e^x)^v
            v=mul(v,e^x)
        if not u:return
        err=product(sub((x,0),e) for e in roots)[1]
        X=x,mul(err,sq(inv(u)))
        w=[N.solve(L(sub(X,e))) for e in roots]+[0]
        assert not total(w)
        images=[]
        for l in (0,101):
            y=total(rot(w[l+j],d-3*j) for j in range(101))
            images.append(y^(tr(y)*s))
        # dx/dz=-B/(z-f)^2, so dz/(2Z)= +/- x^(g-1) dx/(2y).
        a=mul(root(v),inv(u))
        for _ in range(g-1):a=mul(x,a)
        tang=0
        for j in range(g):
            tang^=tr(N.solve(a))<<(3*j)
            a=mul(a,z)
        return tang,images[0]^(images[1]<<d)
    T=Elimination()
    rng=Random(100607)
    for i in range(315):
        v=make_col(rng.getrandbits(303))
        if v:T.add(*v)

    assert len(T)==300 and not T.kernel
    print("odd-model norm tangent rank",len(T))
    return [T.solve(1<<i) for i in range(300)]


if __name__=="__main__":
    if not __debug__:raise SystemExit("Leave assertions enabled")
    from pathlib import Path
    import runpy
    other=runpy.run_path(str(Path(__file__).with_name("twist-exclusion.py")))
    V=audit(607,607,101,2,0)
    T=other["columns"]()
    assert V==[T.get(1<<i) for i in range(300)]
    print("all 300 binary basis images agree")

