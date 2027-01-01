"""Invariant tangent calculation at 611, reusing trace arithmetic from ../sieve/twelve.py."""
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
    # Relative circular units for q-primary motion. Index a is the automorphism.
    def projected(h,order,q):
        # Choose basis on Q-units modulo sign and H-orbit sums
        unused=set(range(1,q//2+1))
        qreps=set()
        while unused:
            a=min(unused)
            orb=[a*pow(h,i,q)%q for i in range(order)]
            for x in orb:unused.remove(min(x,q-x))
            qreps.update(orb[:-1])
        assert len({idx(pow(h,j,p)) for j in range(d)})==order
        shift = transform(E[idx(h)])
        def real(s):
            return signs(lambda j:signbit(idx(j*h)) & s)
        cols=[]
        for f0 in range(q,p+1,2*q):
            if p%f0:continue
            # gamma a multiplier mod f0. eta_{ga/2} / eta_{a/2} analog for sine.
            h1=h%f0
            if not h1%2:h1+=f0
            for a in range(1,f0):
                if a%q not in qreps:continue
                if any(f0%l==0 and l!=q and a%l==l-1 for l in ps):continue
                if gcd(a,f0)>1:continue
                m0=p//f0*a
                x=0
                for i in range(1,h1,2):x ^= E[idx(i*m0*((p+1)//2))]
                y=E[idx(h1*m0*((p+1)//2))]
                cols.append((mul(x,inv(y)),signs(lambda j:(j*a*h1//f0-j*a//f0)%2)))
        rank = len(Elimination(x for x,_ in cols))
        joint=len(Elimination(x^(v<<d) for x,v in cols))
        print('projection',p,q,order,d,rank,joint,d-d//order,flush=True)
        assert len(cols)==joint==d-d//order
        return cols,shift,real

    assert gcd(b0,p)==1
    print('row',p,Q,tau,r,b0,l,flush=True)
    moving,sh,perm=projected(tau,r,Q)
    assert (p,Q,r,b0,l)==(611,47,23,469,0)
    assert len(bits)==1
    assert all(any(pow(q,j,p//q) in (tau%(p//q),-tau%(p//q)%(p//q)) for j in range(d)) for q in ps)
    tests=[(Elimination(x|(v<<d) for x,v in moving),sh,perm)]
    for c in (0,1,-1,2):
        D=sq(E[1]) if c==2 else 0
        s0=signs(lambda j:3*j>p) if c==1 else signs(lambda j:6*j<p) if c==-1 else 0
        matches=[]
        for k in range(d+1):
            v=((1<<k)-1)^s0
            z=(D^sh(D))|((v^perm(v))<<d)
            if tests[0][0].solve(z) is not None:
                matches.append(k)
                assert c!=2 and z==0 and v in (0,mask)
        print('initial',c,matches,flush=True)
    N=Elimination()
    seq=[idx(2**j) for j in range(d)]
    for i,j in enumerate(seq):N.add(E[j],1<<i)
    assert len(N)==d and seq[138]==idx(b0)
    def total(v):
        a=0
        for u in v:a^=u
        return a
    s=mask//4095
    def tr(a):return sum((((a>>i)&s).bit_count()%2)<<i for i in range(12))
    def trace(a):return tr(N.solve(a))
    def rot(x,i):return ((x<<i)&mask)^(x>>(d-i))
    def nu(a):return total(rot(N.solve(a[j]),d-12*j) for j in range(r))
    inds=list(range(0,d,12))+list(range(6,d,12))
    labels=[eta(seq[j]) for j in inds]
    U=Elimination()
    for x,y in moving:U.add(N.solve(x),y)
    assert len(U)==264
    # Cross-check fixed tangent labels using one branch as infinity.
    # Same coefficient arithmetic, different curve, samples and representatives.
    def odd_model(u,T,seed):
        branch=labels[-1]
        B=product([u]+[sub(branch,e) for e in labels[:-1]])
        roots=[product([B,inverse(sub(e,branch))]) for e in labels[:-1]]
        J=Elimination()
        rng=Random(seed)
        for _ in range(286):
            x=rng.getrandbits(d)
            if not x:continue
            z=branch[0]^mul(B[0],inv(x))
            value,der=1,0
            for e,_ in roots:
                value,der=mul(value,x^e),mul(der,x^e)^value
            if not value or not der:continue
            err=product(sub((x,0),e) for e in roots)[1]
            X=x,mul(err,sq(inv(der)))
            col=[L(sub(X,e)) for e in roots]+[0]
            assert not total(col)
            vals=[nu(col[:r]),nu(col[r:])]
            vals=[v^(tr(v)*s) for v in vals]
            a=mul(root(value),inv(der))
            for _ in range(g-1):a=mul(x,a)
            tangent=0
            for j in range(g):
                tangent^=trace(a)<<(12*j)
                a=mul(a,z)
            J.add(tangent,vals[0]^(vals[1]<<d))
        assert len(J)==264 and not J.kernel
        assert all(J.solve(1<<i)==T.solve(1<<i) for i in range(264))
        print('odd model agrees on all 264 basis images',flush=True)

    def test(c,inf):
        u=one if not c else product((add if c==1 else sub)(one,e) for e in labels)
        def evalF(z):
            a,b=u[0],0
            for e,w in labels:b=mul(b,z^e)^a;a=mul(a,z^e)
            return a,b
        def make_col(z):
            v,w=evalF(z)
            if not w:return
            err=product([u]+[sub((z,0),e) for e in labels])[1]
            X=z,mul(err,sq(inv(w)))
            col=[L(sub(X,e)) for e in labels]
            assert total(col)==L(u)
            a=mul(root(v),inv(w))
            tang=0
            for j in range(g):
                tang^=trace(a)<<(12*j)
                a=mul(a,z)
            vals=[nu(col[:r]),nu(col[r:])]
            vals=[x^(tr(x)*s) for x in vals]
            return tang,vals[0]^(vals[1]<<d)
        T=Elimination()
        rng=Random(100611+2*c+inf)
        base=None
        for i in range(280):
            v=make_col(rng.getrandbits(d))
            if v:
                if not base:base=v
                T.add(v[0]^base[0],v[1]^base[1])
        assert len(T)==264 and not T.kernel
        if not inf:odd_model(u,T,1611+17*c)
        def check(v):
            y=T.solve(v)
            nA,nB=U.solve(y&mask),U.solve(y>>d)
            assert nA is not None and nB is not None
            result=[]
            for k in range(12):
                ordered=sorted((seq[(i+k)%d],int(bool((nB if i%12 else nA)&lookup[seq[(i-i%12+k)%d]]))) for i in inds)
                h=sum(3*j>p if c==1 else 6*j<p if c==-1 else 0 for j,b in ordered)%2
                result.append(sum(ordered[j][1]!=ordered[(j+1)%(2*r)][1] for j in range(h,2*r,2)))
            return sum(result)
        if inf:
            f0=u[0];S=total(e[0] for e in labels)
        else:
            f0,der=evalF(int(c!=0))
            S=mul(der,inv(f0))
        def vec(a):
            key=trace(a)
            if inf:return key<<(12*g-12)
            if c:return key*((1<<(12*g))-1)//4095
            return key
        v=inv(root(f0))
        deep=check(vec(v))
        shallow='-'
        if c or inf:
            j=art.solve(S)
            if j==1:j=0
            shallow='AS' if j is None else check(vec(mul(v,inv(j^1))))
        print('twist',c,inf,'rank',len(T),'deep',deep,'shallow',shallow,flush=True)
        assert deep and shallow
    for c,i in [(0,False),(0,True),(1,False),(-1,False)]:test(c,i)

if not __debug__: raise SystemExit("Leave assertions enabled")
audit(611,47,23,469,0)
