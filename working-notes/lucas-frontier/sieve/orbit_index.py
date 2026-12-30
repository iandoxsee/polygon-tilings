"""Relative unit ranks and genus-two tests. See orbit_index.md. Python 3.10+."""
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


def audit(p,Q,b0=0,r=3):
    ps=primes(p)
    ids=[j for j in range(1,p//2+1) if gcd(j,p)==1]
    d=len(ids)
    def idx(n):
        i=n%p
        return min(i,p-i)
    def action(q,h):
        return next(j for j in range(1,p) if gcd(j,p)==1 and j%(p//q)==1 and len({pow(j,u,q) for u in range(q-1)})==h)
    gamma=action(Q,r)
    tau=gamma
    assert p==prod(ps) and r==3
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

    assert all(p//l>l+1 for l in ps)
    moving,sh,perm=projected(tau,r,Q)
    other=next(l for l in ps if (b0-1)%l!=0)
    n2=len({pow(b0,i,p) for i in range(d)})
    assert b0%(p//other)==1 and n2%2 and pow(b0,n2,p)==1
    bridge,sh2,perm2=projected(b0,n2,other)
    assert any(tau%(p//other)==pow(other,j,p//other) or (-tau)%(p//other)==pow(other,j,p//other) for j in range(d)) or other==Q
    tests=[(Elimination(x|(v<<d) for x,v in cols),t,pr) for cols,t,pr in [(moving,sh,perm),(bridge,sh2,perm2)]]
    for c in (0,1,-1,2,3):
        D=sq(E[1]) if c==2 else 0
        s0=signs(lambda j:3*j>p) if c==1 else signs(lambda j:6*j<p) if c==-1 else signs(lambda j:4*j>p) if c==3 else 0
        matches=[]
        for k in range(d+1):
            v=((1<<k)-1)^s0
            vs=[(D^t(D))|((v^pr(v))<<d) for _,t,pr in tests]
            if all(test.solve(z) is not None for z,(test,_,_) in zip(vs,tests)):
                matches.append(k)
                assert c!=2 and not any(vs)
        print('initial',c,matches,flush=True)
    indices=[idx(n*pow(tau,j,p)) for n in (1,b0) for j in range(r)]
    print('traces',indices)
    assert len(set(indices))==2*r
    f0 = indices[-1]
    ids = indices[:-1]
    m = len(ids)
    K = d*m

    def pack(values):
        return sum(x<<(d*i) for i,x in enumerate(values))

    def run(c,infinity):
        def term(i):
            if c==0:
                return one
            if c==3:
                return eta(i)
            return add(one,eta(i)) if c>0 else sub(one,eta(i))
        U = product(term(i) for i in indices)
        dx = [sub(eta(i),eta(f0)) for i in ids]
        B = product([U]+[neg(x) for x in dx])
        roots = [product([B,inverse(x)]) for x in dx]
        assert all(mul(x[0],y[0])==B[0] for x,y in zip(roots,dx))

        # Sort the real roots via the signed reciprocal of each
        # denominator. A larger folded index means a smaller trace.
        allow = [[0]*d for _ in ids]
        globals_ids=[j for j in range(1,p//2+1) if gcd(j,p)==1]
        for posj,jreal in enumerate(globals_ids):
            j=jreal
            folded = [idx(j*a) for a in indices]
            if c==0:
                sign=0
            elif c==1:
                sign=sum(3*i>p for i in folded)
            elif c==-1:
                sign=sum(6*i<p for i in folded)
            else:
                sign=sum(4*i>p for i in folded)
            sign += sum(i<folded[-1] for i in folded[:-1])
            side = lambda i: (-1 if sign%2 else 1)*(folded[-1]-folded[i])
            order = sorted(range(m),key=lambda i:(side(i)>0,-side(i)))
            for pos,i in enumerate(order):
                allow[i][posj]=1<<((posj)*(g+1)+(pos+1)//2)
        center=1 if c in (1,-1) else 0
        den=1 if infinity else inv(center^E[f0])
        x0=0 if infinity else mul(B[0],den)
        matrix = Elimination()
        for i in range(m):
            for x,v in moving:
                extra=sum(allow[i][j] for j in range(d) if v>>j&1)
                matrix.add((x<<(i*d))|(extra<<K))
        rank0=len(matrix)
        assert rank0==m*len(moving)
        torsion=Elimination()
        for i,X in enumerate(roots):
            col=[L(sub(X,Y)) if i!=j else 0 for j,Y in enumerate(roots)]
            for a in col[:]:
                col[i]^=a
            for e in bits:
                w=pack(mul(e,a) for a in col)
                matrix.add(w)
                torsion.add(w)
        rank1=len(matrix)
        assert rank1-rank0==len(torsion)==len(bits)*2*g

        def tangent(x,delta):
            return pack(mul(delta,power) for power in ascending(x))

        def ascending(x):
            t=1
            for _ in range(g):
                yield t
                t=mul(t,x)

        def point(x):
            # Evaluate f, f' via simultaneous Horner recurrence.
            fval,df=1,0
            for e,_ in roots:
                fval,df=mul(fval,x^e),mul(df,x^e)^fval
            y=root(fval)
            inv(y)
            return y,df

        def kummer(x,df):
            # A preliminary lift (x,0) and one Newton correction.
            _,error=product(sub((x,0),R) for R in roots)
            X=x,mul(error,sq(inv(df)))
            factors=[sub(X,R) for R in roots]
            assert product(factors)[1]==0
            return pack(map(L,factors))

        rng=Random(20261230+p+11*c+infinity)
        targets=Elimination()

        target_rank=g*d-2*g*len(bits)
        offset=K+d*(g+1)
        def pool():
            for _ in range(d*g+150):
                x=rng.getrandbits(d)
                try:
                    y,df=point(x)
                    inv(df)
                except ZeroDivisionError:
                    continue
                yield tangent(x,mul(y,inv(df))),kummer(x,df)
        for w,v in pool() :
            if targets.solve(w) is not None:
                continue
            targets.add(w)

            matrix.add(v|(w<<offset))
            if len(targets)==target_rank:
                break
        assert len(targets)==target_rank
        assert len(matrix)==rank1+target_rank

        derivative=mul(B[0],sq(den))
        y,df=point(x0)
        deep=tangent(x0,mul(derivative,inv(y)))
        deep_test = "matrix" if targets.solve(deep) is not None else "local"
        if matrix.solve(deep<<offset) is not None:
            deep_test="inconclusive"
        # Work on the actual center point over O/4, including the
        # possibly singular reduction where f' is not invertible.
        if infinity:
            Xc=(0,0)
        else:
            if c==0:
                z0=add(one,one)
            elif c==1:
                z0=neg(one)
            elif c==-1:
                z0=one
            else:
                z0=(0,0)
            Xc=product([B,inverse(sub(z0,eta(f0)))])
        assert Xc[0]==x0
        assert product(sub(Xc,e) for e in roots)[1]==0
        center_D=[L(sub(Xc,e)) for e in roots]
        assert matrix.solve(pack(center_D)) is not None
        for e in bits:
            matrix.add(pack(mul(e,v) for v in center_D))
        if len(matrix)!=rank1+target_rank+len(bits)-1:
            deep_test='inconclusive (mixed signs)'
        if not infinity and c==0:
            result='inapplicable'
        else:
            b=art.solve(times(df,derivative,sq(inv(y))))
            if b is None:
                result='AS'
            else:
                # Pick a root with 1+b invertible using the primitive
                # idempotents, built independently from the kernel basis.
                atoms=[1]
                for e in bits:
                    atoms=[u for v in atoms for u in (mul(v,e),mul(v,e^1)) if u]
                assert len(atoms)==len(bits)
                for e in atoms:
                    if mul(e,b)==e:
                        b ^= e
                assert b^sq(b)==times(df,derivative,sq(inv(y)))
                shallow=tangent(x0,times(derivative,inv(y),inv(b^1)))
                local_test = targets.solve(shallow) is None
                missed=matrix.solve(shallow<<offset) is not None
                result="inconclusive" if missed else "local" if local_test else "matrix"
        assert 'inconclusive' not in deep_test and 'inconclusive' not in result
        print('twist',('infinity' if infinity else c),'torsion',rank1-rank0,
              'tangent',len(targets),'unit rank',rank0,'deep',deep_test,'shallow',result,flush=True)
    for c,z in [(0,True),(0,False),(1,False),(-1,False),(3,False)]:
        run(c,z)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for item in argv[1:] or ['1155:7:421','1365:13:781','1995:19:631','2145:13:196']:
        audit(*map(int,item.split(':')))
