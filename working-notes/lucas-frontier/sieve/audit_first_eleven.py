"""Independent finite checks at 11 and 22 using integer polynomial arithmetic.

Run python3 -B audit_first_eleven.py. No PARI/GP or third-party modules.
Power basis 1,xi,...,xi^4 with xi=2 cos(2 pi/11).
"""
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

assert __debug__


class R(tuple):
    def __new__(cls, *args):
        return tuple.__new__(cls, args + (0,) * (5 - len(args)))

    def __neg__(a):
        return R(*(-x for x in a))

    def __add__(a, b):
        if isinstance(b, int):
            b = R(b)
        return R(*(x + y for x, y in zip(a, b)))

    __radd__ = __add__

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if isinstance(b, int):
            return R(*(x*b for x in a))
        z = [0] * 9
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                z[i+j] += x*y
        for i in (8,7,6,5):
            for j, c in enumerate((-1,-3,3,4,-1)):
                z[i-5+j] += z[i]*c
        return R(*z[:5])

    __rmul__ = __mul__

    def __mod__(a, m):
        return R(*(x % m for x in a))

    def exact(a, m):
        assert a % m == R(0)
        return R(*(x // m for x in a))

    def __pow__(a, n, m=None):
        assert n >= 0
        z = R(1)
        for bit in bin(n)[2:]:
            z *= z
            if bit == '1':
                z *= a
            if m is not None:
                z %= m
        return z


def inv(x):
    y = pow(x, 9*(3**5 - 1) - 1, 27)
    assert x*y % 27 == R(1)
    return y


def span(vectors):
    s = {R(0)}
    for v in vectors:
        s = {(w+i*v) % 3 for i in range(3) for w in s}
    return s


def local(A, B, X, dx):
    # Work modulo 27. Standard division polynomials of y^2=x^3+Ax^2+Bx.
    A, B, X = A % 27, B % 27, X % 27
    f = X*(X*X+A*X+B) % 27
    Y = pow(f, (3**5+1)//4, 27)
    for _ in range(2):
        Y = (Y+(f-Y*Y)*inv(2*Y)) % 27
    assert Y*Y % 27 == f

    @lru_cache(None)
    def psi(n):
        if n < 2:
            return R(n)
        if n == 2:
            return 2*Y % 27
        if n == 3:
            return (3*X**4 + 4*A*X**3 + 6*B*X**2 - B*B) % 27
        if n == 4:
            return (2*Y*(2*X**6 + 4*A*X**5 + 10*B*X**4 -
                         10*B**2*X**2 - 4*A*B**2*X - 2*B**3)) % 27
        h = n//2
        if n % 2:
            return (psi(h+2)*psi(h)**3 - psi(h-1)*psi(h+1)**3) % 27
        return (psi(h)*inv(2*Y)*(psi(h+2)*psi(h-1)**2 -
                                 psi(h-2)*psi(h+1)**2)) % 27

    k = next(i for i in range(1, 300) if psi(i) % 3 == R(0))
    phi = X*psi(k)**2 - psi(k+1)*psi(k-1)
    omega = (psi(k+2)*psi(k-1)**2 - psi(k-2)*psi(k+1)**2)*inv(4*Y)
    assert (omega**2-phi*(phi**2+A*phi*psi(k)**2+B*psi(k)**4)) % 27 == R(0)
    z = (-phi*psi(k)*inv(omega)) % 27
    # Formal parameter z=-x/y. The invariant differential has
    # expansion (1+A*z^2+...) dz, so log(z)=z+A*z^3/3 modulo 27.
    log = (z + A*(z**3).exact(3)) % 27
    return k, z.exact(3), log.exact(3), dx*inv(2*Y) % 3


xi = R(0,1)
conj = [R(2), xi]
for i in range(2, 12):
    conj.append(xi*conj[-1]-conj[-2])
assert conj[-1] == R(2) and sum(conj[1:6]) == R(-1)
roots = a,b,d,e = conj[1:5]


def curve(c):
    u = prod(1+c*x for x in roots)
    return u*(a-b)*(e-d), u*(a-d)*(e-b), u*(e-b)*(e-d)


def three(c):
    r,t,M = curve(c)
    assert (r*t*(r-t)) % 3 != R(0)
    centers = [None,-2,2,0] if c == 0 else [-c,c,0,None]
    rk = 2 if c == 0 else 1
    rows = []
    for z in centers:
        if z is None:
            x,dx = M, M*(e-a)
        else:
            w = inv(z-e)
            x,dx = M*(z-a)*w, M*(a-e)*w*w
        k,param,v,h = local(-r-t,r*t,x,dx)
        print(c,z,'order',k,'parameter/3',tuple(param),'log/3',tuple(v),'dx/(2y)',tuple(h))
        rows.append((k,param,v,h))
    L = [row[2] for row in rows[:rk]]
    assert len(span(L)) == 3**rk
    for z,(k,param,v,h) in zip(centers,rows):
        assert len(span(L+[h])) == 3**(rk+1)
        if c == 0 and z != 0 or c and z == -c:
            assert v % 3 in span(L)
        elif c == 1 and z is None:
            assert rows[0][0] == k == 120
            extra = (v+L[0]).exact(3) % 3
            assert extra == (param+rows[0][1]).exact(3) % 3
            assert len(span(L+[h,extra])) == 3**(rk+2)
            # All perturbations of w=1/z at infinity modulo 27.
            for j in range(9):
                x1 = M*(1-3*j*a)*inv(1-3*j*e)
                order,_,log1,_ = local(-r-t,r*t,x1,dx)
                assert order == 120
                shifted = (log1+L[0]).exact(3) % 3
                assert shifted == (extra+40*j*h) % 3
                assert shifted not in span(L)
            print('second digit',tuple(extra),'and all nine nearby inputs checked')
        else:
            assert len(span(L+[h,v])) == 3**(rk+2)


for c in (-1,0,1):
    three(c)


def fold(index):
    return min(index%11, -index%11)


def sign_unit(i):
    # Real embeddings in descending order of xi. Negative iff i*j folds to 4 or 5.
    return sum(1 << (j-1) for j in range(1,6) if fold(i*j) >= 4)


def sign_diff(i,j):
    return sum(1 << (k-1) for k in range(1,6) if fold(i*k) > fold(j*k))


def all_classes(generators):
    reps = [(R(1),0)]
    for u,s in generators:
        reps += [(v*u, t^s) for v,t in reps]
    return reps


units = all_classes([(R(-1),31)] + [(1+conj[i],sign_unit(i)) for i in range(1,5)])
assert len({s for v,s in units}) == 32
assert all(prod(1+c*conj[j] for j in range(1,6)) in (R(1),R(-1)) for c in (-1,1))
assert prod(2-conj[j] for j in range(1,6)) == R(11)
sq = {w*w % 8 for z in product(range(4),repeat=5) if (w:=R(*z)) % 2 != R(0)}
assert len(sq) == 496


def classify():
    counts = [0,0,0]
    for v,s in units:
        if sum(((s >> j)^(s >> (j+1))) & 1 for j in range(4)) > 1:
            continue
        for sign,h,q,eps in product((-1,1),range(3),range(8),range(2)):
            if not (h%2 or q%2):
                continue
            f = h*h-2*q-sign*q*xi
            assert f % 2 != R(0)
            if v*f*11**eps % 8 in sq:
                # Full signature rank identifies the class of v.
                minus = 1  # 1-xi_j negative only at j=1
                key = [minus,0,sign_unit(1)]
                candidates = [i for i,b in enumerate(key) if s in (b,31^b)]
                assert len(candidates) == 1
                counts[candidates[0]] += 1
    print('dyadic survivors',counts)
    assert counts == [4,20,4]


classify()

# Tabulate the 64 classes of dyadic units modulo squares. Use the five
# global units and 2-xi, and extend greedily if they are locally dependent.
lookup = {}
classes = units + [(v*(2-xi),s) for v,s in units]
classes += [(2*v,s) for v,s in classes]
labels = [R(1)]
for w in [R(-1)]+[1+z for z in roots]+[2-xi]+[1+2*xi**i for i in range(5)] + [R(5)]:
    if len(labels) == 64:
        break
    if any(w*v % 8 in sq for v in labels):
        continue
    labels += [v*w % 8 for v in labels]
assert len(labels) == 64
for i,v in enumerate(labels):
    for z in sq:
        lookup[v*z % 8] = i
assert len(lookup) == 31*2**10


def dyadic(z):
    assert z != R(0)
    bit = 0
    while z % 2 == R(0):
        z = z.exact(2)
        bit ^= 64
    return bit | lookup[z % 8]


def pair(x,y):
    return dyadic(x) | (dyadic(y) << 7)


def descend(c):
    r,t,M = curve(c)
    # Signs of u,r,t,t-r using t-r=u*(a-e)*(d-b).
    assert t-r == prod(1+c*x for x in roots)*(a-e)*(d-b)
    usign = 0
    for i in range(1,5):
        if c == 1:
            usign ^= sign_unit(i)
        elif c == -1:
            usign ^= sum(1 << (k-1) for k in range(1,6) if fold(i*k) == 1)
    sr = usign^sign_diff(1,2)^sign_diff(4,3)
    st = usign^sign_diff(1,3)^sign_diff(4,2)
    sd = usign^sign_diff(1,4)^sign_diff(3,2)
    # Kummer pairs at 0 and r generate the possible real pairs.
    permitted = [{(0,0),((sr^st)>>i&1,1^(sr>>i&1)),(sr>>i&1,(sr^sd^31)>>i&1)}
                 for i in range(5)]
    assert all(len(P)==2 for P in permitted)
    images = {0}
    rng = Random(11022)
    for _ in range(500):
        x = R(*(rng.randrange(2**10) for _ in range(5)))
        f = x*(x-r)*(x-t)
        if f != R(0) and dyadic(f)==0:
            u = pair(x,x-r)
            images |= {u^v for v in images}
    assert len(images)==128
    pairs = [(x,y) for x,s in classes for y,h in classes
             if all((s>>i&1,h>>i&1) in permitted[i] for i in range(5))]
    local = [(x,y) for x,y in pairs if pair(x,y) in images]
    print(c,'real pairs',len(pairs),'after dyadic image',len(local))
    assert len(pairs)==512 and len(local)==(16 if c==0 else 8)


for c in (-1,0,1):
    descend(c)
print('All checks passed.')
