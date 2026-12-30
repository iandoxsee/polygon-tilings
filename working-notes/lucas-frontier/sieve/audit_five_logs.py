"""Independent division-polynomial test over six real cyclotomic fields.
Standard Python 3. No external data or packages. Run with assertions enabled.
"""
from functools import lru_cache
from math import gcd, prod

assert __debug__

# Entries are indices after 1, expected global logarithm rank, local orders.
# Rows within one conductor correspond to c=-1,0,1 in that order.
# Centers are -c,c,0,infinity for nonzero c and infinity,-2,2,0 otherwise.
ROWS = {
    17: [((2,3,5),1,[3304]*4), ((2,3,5),3,[3304]*4),
         ((2,3,7),1,[1652,413,59,413])],
    19: [((2,3,4),1,[9970]*4), ((2,3,4),2,[9970]*4),
         ((2,4,8),1,[1396,1396,9772,9772])],
    23: [((2,3,9),1,[88420,88420,88420,17684]),
         ((2,3,9),3,[17684,88420,88420,88420]),
         ((2,3,8),1,[29458,88374,29458,29458])],
    25: [((2,6,9),1,[29362]*4), ((2,3,7),3,[29458]*4),
         ((2,6,8),1,[2462,1231,7386,3693])],
    29: [((2,3,5),1,[2390716]*4), ((2,3,4),2,[2390578]*4),
         ((2,3,7),1,[2390506]*4)],
    49: [((2,10,16),1,[5230232656]*4), ((2,3,5),3,[5230214020]*4),
         ((2,3,5),1,[5230214020]*4)]
}


def factors(k):
    p = 2
    while p*p <= k:
        if k%p == 0:
            yield p
            while k%p == 0:
                k //= p
        p += 1
    if k > 1:
        yield k


def basis(n):
    # eta_i = zeta^i + zeta^(-i) via the two-step recurrence.
    # 1 + sum eta_(j*n/p) for 1<=j<= (p-1)/2 vanishes at eta_1.
    p, = factors(n)
    g = n//p*((p-1)//2)
    polys = [[2],[0,1]]
    while len(polys) <= g:
        z = [0] + polys[-1]
        for i,x in enumerate(polys[-2]):
            z[i] -= x
        polys.append(z)
    pol = [1]+[0]*g
    for j in range(n//p,g+1,n//p):
        for i,x in enumerate(polys[j]):
            pol[i] += x
    assert pol[-1] == 1
    return [-x for x in pol[:-1]]


class R(tuple):
    def __new__(cls, *args):
        assert len(args) <= g
        return tuple.__new__(cls, args + (0,)*(g-len(args)))

    def __neg__(a):
        return R(*(-x for x in a))

    def __add__(a, b):
        if isinstance(b, int):
            b = R(b)
        return R(*(x+y for x,y in zip(a,b)))

    __radd__ = __add__

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        if isinstance(b,int):
            return R(*(x*b for x in a))
        z = [0]*(2*g-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    z[i+j] += x*y
        for i in range(2*g-2,g-1,-1):
            if z[i]:
                for j,c in enumerate(reduction):
                    z[i-g+j] += z[i]*c
        return R(*z[:g])

    __rmul__ = __mul__

    def __mod__(a,m):
        return R(*(x%m for x in a))

    def exact(a,m):
        assert a%m == R(0)
        return R(*(x//m for x in a))

    def __pow__(a,n,m=None):
        assert n >= 0
        z = R(1)
        for b in bin(n)[2:]:
            z *= z
            if b == '1':
                z *= a
            if m is not None:
                z %= m
        return z


def setup(n):
    global reduction,g,eta
    reduction = basis(n)
    g = len(reduction)
    assert next(i for i in range(1,n) if pow(3,i,n) in (1,n-1)) == g
    eta = [R(2), R(0,1)]
    for i in range(2,n+1):
        eta.append(eta[1]*eta[i-1]-eta[i-2])
    assert eta[n] == R(2)


def inv(a):
    b = pow(a,3*(3**g-1)-1,9)
    assert a*b%9 == R(1)
    return b


def sqrt9(a):
    # Decompose multiplicative order into odd and two-power parts.
    order = 3**g-1
    two = order & -order
    odd = order//two
    y = pow(a,(odd+1)//2,3)
    if y*y%3 != a%3:
        # Find a generator of the 2-primary subgroup, then try each phase.
        assert two > 2
        w = next(b for i in range(1,100)
                 if pow(b:=pow(R(i%3,i//3%3,i//9%3,i//27),odd,3),two//2,3) != R(1)
                 and b != R(0))
        for _ in range(two):
            y = y*w%3
            if y*y%3 == a%3:
                break
    assert y*y%3 == a%3 and y != R(0)
    y = (y+(a-y*y)*inv(2*y))%9
    assert y*y%9 == a%9
    return y


def local(A,B,X,dx,k):
    # Standard division polynomials on y^2=x^3+Ax^2+Bx.
    A,B,X = A%9,B%9,X%9
    Y = sqrt9(X*(X*X+A*X+B))
    inv2y = inv(2*Y)

    @lru_cache(None)
    def psi(n):
        if n < 2:
            return R(n)
        if n == 2:
            return 2*Y%9
        if n == 3:
            return (3*X**4 + 4*A*X**3 + 6*B*X**2 - B*B)%9
        if n == 4:
            return (2*Y*(2*X**6 + 4*A*X**5 + 10*B*X**4 -
                         10*B**2*X**2 - 4*A*B**2*X - 2*B**3))%9
        h = n//2
        if n%2:
            return (psi(h+2)*psi(h)**3 - psi(h-1)*psi(h+1)**3)%9
        return (psi(h)*inv2y*(psi(h+2)*psi(h-1)**2 -
                              psi(h-2)*psi(h+1)**2))%9

    # Confirm exact reduction order k, including every proper maximal divisor.
    assert psi(k)%3 == R(0)
    assert all(psi(k//p)%3 != R(0) for p in factors(k))
    phi = X*psi(k)**2-psi(k+1)*psi(k-1)
    omega = (psi(k+2)*psi(k-1)**2-psi(k-2)*psi(k+1)**2)*5*inv2y
    assert (omega**2-phi*(phi**2+A*phi*psi(k)**2+B*psi(k)**4))%9 == R(0)
    z = (-phi*psi(k)*inv(omega))%9
    return z.exact(3), dx*inv2y%3


def span(vectors):
    s = {R(0)}
    for v in vectors:
        s = {(w+i*v)%3 for i in range(3) for w in s}
    return s


def curve(c,inds):
    a,b,d,e = roots = [eta[i] for i in (1,)+inds]
    u = prod(1+c*x for x in roots)
    r,t,M = u*(a-b)*(e-d),u*(a-d)*(e-b),u*(e-b)*(e-d)
    assert t-r == u*(a-e)*(d-b)
    return r,t,M


def check(n,c,inds,rk,orders):
    assert all(gcd(i,n)==1 for i in inds)
    a,e = eta[1],eta[inds[-1]]
    r,t,M = curve(c,inds)
    assert r*t*(r-t)%3 != R(0)
    centers = [None,-2,2,0] if c==0 else [-c,c,0,None]
    central = 3 if c==0 else 1
    rows = []
    for z,k in zip(centers,orders):
        if z is None:
            x,dx = M,M*(e-a)
        else:
            w = inv(z-e)
            x,dx = M*(z-a)*w,M*(a-e)*w*w
        rows.append(local(-r-t,r*t,x,dx,k))
    L = [v for v,h in rows[:central]]
    assert len(span(L)) == 3**rk
    for i,(v,h) in enumerate(rows):
        assert len(span(L+[h,v])) == 3**(rk+1+(i>=central))
    print(n,'c',c,'indices',(1,)+inds,'log rank',rk,'orders',orders,flush=True)


if __name__ == '__main__':
    for n,rows in ROWS.items():
        setup(n)
        for c,data in enumerate(rows,-1):
            check(n,c,*data)
    print('All 72 logarithm and derivative tests passed.')
