"""Recompute the higher-genus binary tests in a trace power basis.

For 277 and 349 compile the accompanying trace_points.cpp first. Residues are polynomials in
eta modulo Psi_p. Lift values to
pairs (x,A) with A=(sigma(x)-x*x)/2 mod 2. Newton correction of x is
performed on the entire product, choosing a square modulo four. Use an
independent sequence of test points. Check rank as well as nonmembership.
"""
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


def audit(p,h=1):
    H,r,gamma = {277:(23,23,113),349:(29,29,64),163:(27,3,8), 397:(33,3,27), 491:(35,5,128)}[p]
    d = (p-1)//2
    tau = pow(gamma,H//r,p)
    g = r-1
    mask = (1<<d)-1
    def idx(n):
        i = n%p
        return min(i,p-i)
    def signbit(i):
        return 1<<(i-1)
    def signs(stop):
        return sum(signbit(j) for j in range(1,d+1) if stop(j))

    E = [0,2]
    for _ in range(2,d+1):
        E.append((E[-1]<<1)^E[-2])
    f = 1
    for e in E:
        f ^= e
    assert f.bit_length() == d+1
    E[d] ^= f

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
    root = transform(E[d])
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
    units = [(L(neg(one)),mask)]
    q = one
    for i in range(1,d):
        q = add(q,eta(i))
        units.append((L(q),signs(lambda j: j*(2*i+1)//p%2)))

    def projected(h,order):
        assert len({idx(pow(h,j,p)) for j in range(d)})==order
        shift = transform(E[idx(h)])
        def real(s):
            return signs(lambda j: signbit(idx(j*h)) & s)
        cols = [(x^shift(x), v^real(v)) for x,v in units]
        rank = len(Elimination(x for x,_ in cols))
        assert rank == d-d//order
        print('projection',order,rank)
        return cols,shift,real

    print('prime',p,'degree',d,'places',len(bits))
    cols,sh,perm = projected(gamma,H)
    P = Elimination(x|(v<<d) for x,v in cols)
    x = L(add(one,add(eta(1),eta(1))))
    for k in range(d+1):
        v = (1<<k)-1
        assert P.solve((x^sh(x))|((v^perm(v))<<d)) is None
    print('twice-odd sign patterns excluded')
    moving,_,_ = projected(tau,r)
    indices = [idx(n*pow(tau,j,p)) for n in [1,{277:pow(5,h,p),349:pow(2,h,p)}.get(p,gamma)] for j in range(r)]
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
        for j in range(1,d+1):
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
                allow[i][j-1]=1<<((j-1)*(g+1)+(pos+1)//2)
        center=1 if c in (1,-1) else 0
        den=1 if infinity else inv(center^E[f0])
        x0=0 if infinity else mul(B[0],den)
        matrix = Elimination()
        for i in range(m):
            for x,v in moving:
                extra=sum(allow[i][j] for j in range(d) if v>>j&1)
                matrix.add((x<<(i*d))|(extra<<K))
        rank0=len(matrix)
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
            if p not in (277,349):
                for _ in range(d*g+150):
                    x=rng.getrandbits(d)
                    try:
                        y,df=point(x)
                        inv(df)
                    except ZeroDivisionError:
                        continue
                    yield tangent(x,mul(y,inv(df))),kummer(x,df)
                return
            import subprocess
            from pathlib import Path
            size=(d+63)//64*8
            n=d*g+50
            payload=[f]+[t for pair in roots for t in pair]
            data=subprocess.check_output([str(Path(__file__).with_name("trace_points").resolve()),
                str(d),str(d//len(bits)),str(g),str(n),str(73422+c+infinity)],
                input=b''.join(x.to_bytes(32,'little') for x in payload))
            stride=(1+g+m)*size
            assert len(data)==stride*n
            for j in range(n):
                pos=j*stride
                def getat(k):
                    a=pos+k*size
                    return int.from_bytes(data[a:a+size],'little')
                w=pack(getat(i+1) for i in range(g))
                v=pack(getat(i+1+g) for i in range(m))
                if j<3 or j%997==0:
                    x=getat(0)
                    y,df=point(x)
                    assert w==tangent(x,mul(y,inv(df))) and v==kummer(x,df)
                yield w,v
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
        print('twist',('infinity' if infinity else c),'torsion',rank1-rank0,
              'tangent',len(targets),'unit rank',rank0,'deep',deep_test,'shallow',result,flush=True)
    for c,z in [(0,True),(0,False),(1,False),(-1,False),(3,False)]:
        run(c,z)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for item in argv[1:] or ['163']:
        audit(*map(int,item.split(':')))
