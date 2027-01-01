"""Independent arithmetic replay for orbit-descent.py. Standard Python 3.

Represent O_K/2 by X=eta_1 rather than by zeta_p. Do the interpolation
with an affine coordinate and descending powers at unrestricted x, then
take the H-trace. All checks are exact. Run with assertions enabled.
"""
from functools import reduce
from operator import xor
from math import isqrt
from random import Random

cases = [(163,3,8), (491,5,12), (277,23,2), (349,29,8), (397,11,27)]


def total(values):
    return reduce(xor, values, 0)


class Matrix:
    """Columns in, targets out. Low pivots."""
    def __init__(self):
        self.rows = {}

    def reduce(self, x, y=0):
        while x:
            i = x & -x
            if i not in self.rows:
                break
            a, b = self.rows[i]
            x ^= a
            y ^= b
        return x, y

    def add(self, x, y):
        x, y = self.reduce(x,y)
        if x:
            self.rows[x & -x] = x,y
            return None
        return y

    def __call__(self, x):
        r,y = self.reduce(x)
        assert not r
        return y


def lookup(columns):
    tabs = []
    for j in range(0,len(columns),8):
        t = [0]
        for u in columns[j:j+8]:
            t += [a ^ u for a in t]
        tabs.append(t)

    def apply(x):
        return total(t[u] for t,u in zip(tabs,x.to_bytes(len(tabs),'little')))
    return apply


def audit(p,h,k):
    assert all(p%i for i in range(2,isqrt(p)+1))
    d = p//2
    mask = (1 << d)-1
    fold = lambda i: min(i%p, -i%p)
    order = min(i for i in range(1,d+1) if fold(2**i)==1)
    assert order % h == 0 and h%2
    step = pow(2,order//h,p)
    group = [fold(pow(step,i,p)) for i in range(h)]
    labels = [fold(a*b) for a in (1,k) for b in group]
    assert len(set(labels)) == 2*h

    # C_j(X)=z^j+z^-j, X=z+z^-1. 1+sum C_j gives the degree d modulus.
    C = [0,2]
    for j in range(2,d+1):
        C.append((C[-1]<<1)^C[-2])
    mod = total(C)^1
    assert mod.bit_length() == d+1
    C[-1] ^= mod
    normal = Matrix()
    for i in range(d):
        assert normal.add(C[i+1],1<<i) is None
    coords = [normal(1<<i) for i in range(d)]
    to_normal = lookup(coords)
    from_normal = lookup(C[1:])

    def rem(x):
        while x>>d:
            x ^= mod << (x.bit_length()-1-d)
        return x

    # Four bits of carryless product and eight bits of reduction per step.
    red = [(a<<d)^rem(a<<d) for a in range(256)]
    def mul(x,y):
        tab = [0]
        for i in range(4):
            v = x<<i
            tab += [a^v for a in tab]
        u = 0
        j = 0
        while y:
            u ^= tab[y & 15] << j
            j += 4
            y >>= 4
        while u>>d:
            j = max(0,u.bit_length()-d-8)
            u ^= red[u>>(d+j)] << j
        return u

    def inv(x):
        a,b,c,e = mod,x,0,1
        while b:
            shift = a.bit_length()-b.bit_length()
            if shift < 0:
                a,b,c,e = b,a,e,c
            else:
                a ^= b << shift
                c ^= e << shift
        if a != 1:
            raise ZeroDivisionError
        return rem(c)

    def perm(t,a):
        return sum(((t>>(i-1))&1)<<(fold(a*i)-1) for i in range(1,d+1))

    def automorphism(a):
        return lookup([from_normal(perm(t,a)) for t in coords])
    sq = automorphism(2)
    root = automorphism((p+1)//2)
    sigma = automorphism(step)
    trace = lookup([from_normal(total(perm(t,g) for g in group)) for t in coords])

    # Trace screen from the actual algebra trace and a Boolean matrix
    # of all real negatives, indexed in the original embedding order.
    u = inv(1^C[1])
    bits = sum((to_normal(mul(C[i],u)).bit_count()%2)<<(i-1) for i in range(1,d+1))
    assert all(((bits>>(i-1))&1)==int(i%3==3-p%3) for i in range(1,d+1))
    neg = sum((3*fold(2*j)>p)<<(j-1) for j in range(1,d+1))
    # Column j toggles those i with fold(i*j) in the prefix.
    invneg = sum(((neg>>(i-1))&1)<<(fold(pow(i,-1,p))-1) for i in range(1,d+1))
    changes = [perm(invneg,t) for t in range(1,d+1)]
    assert bits not in (0,mask)
    for toggle in changes:
        bits ^= toggle
        assert bits not in (0,mask)
    print(p,'trace prefixes excluded',d+1,flush=True)

    def project(x):
        return x ^ trace(x)

    # Differences eta_i - eta_j. Use a different reference j=2
    # and test another complete set with j=3.
    signs = Matrix()
    for j in (2,3):
        for i in range(1,d+1):
            if i == j:
                continue
            x = mul(C[j],inv(C[i]^C[j]))
            b = sum((fold(i*l)>fold(j*l))<<(l-1) for l in range(1,d+1))
            val = b ^ total(perm(b,g) for g in group)
            assert signs.add(project(x),val) in (None,0)
    goal = d-d//h
    assert len(signs.rows)==goal

    # Solve Artin-Schreier in the H-fixed subalgebra.
    AS = Matrix()
    kernel = [0]
    used = set()
    for i in range(1,d+1):
        if i in used:
            continue
        used.update(fold(i*g) for g in group)
        v = trace(C[i])
        rel = AS.add(sq(v)^v,v)
        if rel is not None:
            kernel += [rel^a for a in kernel]
    assert len(set(kernel)) == 2**(d//order) and 1 in kernel

    def pair(x,y):
        return x | (y<<d)
    def unpack(t):
        return t & mask,t>>d
    def scale(t,a):
        return pair(*(mul(e,a) for e in unpack(t)))

    # H-trace of a vector at the first component in its orbit.
    def orbit_sum(row):
        acc = 0
        for x in row:
            acc = sigma(acc ^ x)
        return acc

    # Recover the second digits independently in the full ring modulo four.
    # A symmetric p-tuple is a Laurent polynomial in zeta, normalized by
    # subtracting its constant coefficient (the one cyclotomic relation).
    from struct import pack, unpack as unpack_words
    assert 9*p < 65536

    def lift(x):
        v = to_normal(x)
        t = [(v>>i)&1 for i in range(d)]
        return [0]+t+t[::-1]

    def residue(u):
        return from_normal(sum((v%2)<<i for i,v in enumerate(u[1:d+1])))

    def times(u,v):
        def encode(w):
            return int.from_bytes(pack('<%dH'%p,*w),'little')
        z = encode(u)*encode(v)
        w = unpack_words('<%dH'%(2*p),z.to_bytes(4*p,'little'))
        return [(w[i]+w[i+p]-w[0]-w[p])%4 for i in range(p)]

    def digit(u):
        a = times(u,u)
        t = [(a[2*i%p]-v)%4 for i,v in enumerate(u)]
        assert all(v%2==0 for v in t)
        return sq(residue([v//2 for v in t]))

    def actual(a,i,c):
        if c is None:
            return lift(a)
        # Newton step for (eta_i-c)^(-1) modulo 4.
        b = [(int(fold(j)==i)+c)%4 if j else 0 for j in range(p)]
        y = lift(a)
        t = times(b,times(y,y))
        v = [(2*z-w)%4 for z,w in zip(y,t)]
        assert times(v,b)==[0]+[3]*(p-1)
        return v

    for c in (None,1,-1,2,-2):
        rng = Random(1021*p + (0 if c is None else c))
        # Second digit delta(a)=(a^2-sigma_2(a))/2 mod 2.
        A = [C[t] for t in labels]
        DA = [1]*(2*h)
        if c is not None:
            for i,a in enumerate(A):
                b = inv(a^(c%2))
                input_digit = 1 ^ (((c*c+c)//2)%2) ^ (a if c%2 else 0)
                A[i], DA[i] = b, mul(input_digit,sq(sq(b)))
        full = [actual(a,i,c) for a,i in zip(A,labels)]
        assert list(map(digit,full))==DA
        full_sum = [sum(col)%4 for col in zip(*full)]
        S = total(A)
        assert residue(full_sum)==S
        assert sigma(S)==S
        # Affine interpolation. Constant 1 is the highest packed bit.
        origin = 1 << (d*(h-1))
        T = Matrix()
        checks = 0
        for trial in range(10*goal):
            x = rng.getrandbits(d)
            fac = [x^a for a in A]
            # Prefix/suffix products compute f' and all its summands.
            pref = [1]
            for u in fac:
                pref.append(mul(pref[-1],u))
            f = pref[-1]
            suffix = 1
            for j in reversed(range(2*h)):
                pref[j] = mul(pref[j],suffix)
                suffix = mul(suffix,fac[j])
            fp = total(pref[:-1])
            try:
                ifp = inv(fp)
                fi = inv(f)
            except ZeroDivisionError:
                continue
            z = mul(root(f),ifp)
            assert sq(mul(z,fp))==f
            row = origin
            for j in range(h-1):
                row ^= trace(z) << ((h-2-j)*d)
                z = mul(x,z)

            # Solve sum L_i=0 by clearing f^2 in the common denominator.
            wt = [sq(a) for a in pref[:-1]]
            numer = [da^mul(a,u) for a,u,da in zip(A,fac,DA)]
            delta = mul(sq(ifp),total(mul(w,a) for w,a in zip(wt,numer)))
            L = [mul(sq(fi),mul(w,a^delta)) for w,a in zip(wt,numer)]
            assert not total(L)
            if not T.rows:
                # Reconstruct one whole local sample in O/4, including
                # the correction to x, all normalized digits and f itself.
                low = lift(x)
                high = lift(root(delta^digit(low)))
                point = [(u+2*v)%4 for u,v in zip(low,high)]
                assert digit(point)==delta
                norm = [0]+[3]*(p-1)
                for j,a in enumerate(full):
                    diff = [(u-v)%4 for u,v in zip(point,a)]
                    assert digit(diff)==mul(L[j],sq(fac[j]))
                    norm = times(norm,diff)
                assert digit(norm)==0 and residue(norm)==f
            y = pair(project(orbit_sum(L[:h])),project(orbit_sum(L[h:])))
            assert T.add(row,y) in (None,0)
            if len(T.rows)==goal+1:
                checks += 1
                if checks == 7:
                    break
        assert checks==7,(p,c,len(T.rows))

        def key(l,t):
            r = fold(t*l)
            if c is None:
                return -r
            # eta_r > c in exactly these ranges.
            positive = (c==-2 or (c==1 and 6*r<p) or (c==-1 and 3*r<p))
            return (positive,r)

        pairs = []
        for j in range(1,d+1):
            ids = sorted(range(2*h),key=lambda i:key(j,labels[i]))
            pairs.append(list(zip(ids[::2],ids[1::2])))

        def mismatch(t):
            a,b = map(signs,unpack(t))
            count = 0
            for j,edges in enumerate(pairs,1):
                v = [((a if i<h else b)>>(fold(j*group[i%h])-1))&1
                     for i in range(2*h)]
                count += sum(v[i]!=v[l] for i,l in edges)
            assert count%h==0
            return count//h

        def last(t):
            assert sigma(t)==t
            return T(t)
        shift = T(origin)
        e = 1
        for _ in range(order//h-1):
            e = sq(mul(e,S))
        support = mul(e,S)
        assert mul(support,S)==S and sq(support)==support
        assert scale(shift,support)==last(e)
        offsets = [scale(shift,w) for w in kernel]
        failures = [mismatch(v) for v in offsets]
        assert all((n==0)==(w in (0,1)) for w,n in zip(kernel,failures))
        deep = mismatch(last(1))
        if not deep:
            assert S==1 and c in (2,-2)
            r = root(digit(full_sum))
            deep = ('second',mismatch(T((1<<d)^r)))
            assert deep[1]
        obstruction,b = AS.reduce(S)
        if c in (2,-2):
            shallow = '-'
        elif obstruction:
            shallow = 'AS'
        else:
            assert sq(b)^b==S
            start = last(mul(e,b)^1^support)
            shallow = sorted(mismatch(start^a) for a in offsets)
            assert all(shallow)
        print(p,c,'S support',('full' if support==1 else 'zero' if support==0 else 'partial'),'rank',goal,'deep',deep,'shallow',shallow,flush=True)


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for data in cases:
        if len(sys.argv)==1 or str(data[0]) in sys.argv[1:]:
            audit(*data)
