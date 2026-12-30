"""Independent 3-adic checks for two-primes.md with Jacobian arithmetic.
Standard library only. Uses the rank bounds as inputs.
"""
from itertools import product


class R(tuple):
    def __new__(cls, a):
        if isinstance(a, (tuple, list)):
            return tuple.__new__(cls, [n % 27 for n in a])
        return tuple.__new__(cls, [a % 27] + [0]*(g-1))

    def __add__(self, b):
        return R([u+v for u, v in zip(self, R(b))])

    __radd__ = __add__

    def __neg__(self):
        return R([-u for u in self])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        v = [0]*(2*g-1)
        for i, x in enumerate(self):
            for j, y in enumerate(R(b)):
                v[i+j] += x*y
        for i in reversed(range(g, 2*g-1)):
            for j, c in enumerate(coeffs):
                v[i-g+j] -= c*v[i]
        return R(v[:g])

    __rmul__ = __mul__

    def __pow__(self, k):
        if not k:
            return R(1)
        a = self ** (k//2)
        return a*a*self if k%2 else a*a

    def third(self):
        assert all(n%3 == 0 for n in self)
        return R([n//3 for n in self])

    def red(self, m):
        return tuple(n%m for n in self)


def double(P):
    x, y, z = P
    slope = 3*x*x + 2*A*x*z*z + B*z**4
    shift = 4*x*y*y
    nz = 2*y*z
    nx = slope*slope - 2*shift - A*nz*nz
    return nx, slope*(shift-nx)-8*y**4, nz


def add(P, Q):
    x,y,z = P
    d = Q[0]*z**2 - x
    e = Q[1]*z**3 - y
    nz = d*z
    nx = e*e - A*nz*nz - d*d*(x+Q[0]*z*z)
    return nx, e*(x*d*d-nx)-y*d**3, nz


def direction(Q, k):
    x, y = Q
    assert y*y == x*(x*x+A*x+B)
    P = x, y, R(1)
    for bit in bin(k)[3:]:
        P = double(P)
        if bit=="1":
            P = add(P,Q)
    x, y, z = P
    assert z.red(3)==zero
    inv = y**(9*(3**f-1)-1)
    assert y*inv == R(1)
    v = (-x*z*inv).third()
    return v+3*A*v**3


def eta(n):
    a,b = R(2),2-r
    for _ in range(n):
        a,b = b,b*(2-r)-a
    return a


for p,j,c,k in [(11,2,0,248),(11,3,1,240),(13,3,0,32),(13,5,1,24)]:
    coeffs = [-11,55,-77,44,-11] if p==11 else [13,-91,182,-156,65,-13]
    g, f = len(coeffs), 5 if p==11 else 3
    r = R([0,1]+[0]*(g-2))
    s = 2-eta(j)
    b,d = r+s, r*s
    T = (1-r)*(1-s) if c else R(1)
    A,B = -T*b, T*T*d
    one,zero = R(1).red(3), R(0).red(3)
    h = (p+1)//2
    G = (T,T*T) if c else (R(4),2*eta(h)*eta(h*j%p))
    U = direction(G,k)
    lines = [U]
    if p==13 and c:
        H = T*(d-b),T*(-3*b*b+28*b-52)
        V = (direction(H,k)-U).third()
        lines = [U,V,U+V,U-V]
    assert all(v.red(3)!=zero for v in lines)
    hits = [(i,n) for i,v in enumerate(lines)
            for n,D in enumerate([1,d,1-b+d])
            if (v*v*T*D).red(3)==one]
    print(p,c,'directions', [l.red(3) for l in lines], 'hits', hits)
    assert hits == ([(0,0)] if len(lines)>1 else [])
    if hits:
        for i,m in product(range(3),range(2)):
            ans = ((U+3*i*V)**2*T*(1-3*m*b)).red(9)
            print('second digit',i,m,ans)
            assert any(ans[1:])
