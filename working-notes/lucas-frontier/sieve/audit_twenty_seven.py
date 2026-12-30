"""Independent checks for twenty-seven.md. Python 3, no packages.
Reuses the local abscissas and reduction multipliers in the GP certificate.
The residue-unit arithmetic, linear algebra and formal points are independent.
"""
from functools import lru_cache
from pathlib import Path
import re

g = 9
coeffs = [1,9,0,-30,0,27,0,-9,0]
unit_ids = [i for i in range(1,14) if i%3]
sine_ids = [i for i in range(3,27,2) if i%3]
mod = 8

class R(tuple):
    def __new__(cls, a):
        if isinstance(a, (tuple, list)):
            return tuple.__new__(cls, [n % mod for n in a])
        return tuple.__new__(cls, [a % mod] + [0]*(g-1))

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

    def red(self, m):
        return tuple(k%m for k in self)

    def inv(self):
        assert mod==25
        a = self**(5*(5**9-1)-1)
        assert self*a == R(1)
        return a


def rank(rows,p):
    pivots = {}
    for v in rows:
        v = [x%p for x in v]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i in pivots:
                v = [(x-v[i]*y)%p for x,y in zip(v,pivots[i])]
            else:
                pivots[i] = [x*pow(v[i],-1,p)%p for x in v]
                break
    return len(pivots)


def elements():
    roots=[R(2),R([0,1]+[0]*7)]
    for _ in range(2,14):
        roots.append(roots[-1]*roots[1]-roots[-2])
    return roots


def signs(j):
    return [1]+[(r*j//27)%2 for r in sine_ids]


def word(i):
    return [(i>>k)&1 for k in range(9)]


def dyadic():
    global units
    units=[R(-1)]+[sum(roots[1:r//2+1],R(1)) for r in sine_ids]
    mapping={}
    for i in range(512):
        bits=word(i)
        key=tuple(sum(u*v for u,v in zip(bits,signs(j)))%2 for j in unit_ids)
        mapping[key]=i
    assert len(mapping)==512
    for k in range(10):
        for s in (1,-1):
            i=mapping[tuple(([1]*k+[0]*(9-k))[::s])]
            y=1+2*roots[1]
            for bit,x in zip(word(i),units):
                if bit:
                    y=y*x
            for e in (0,1):
                assert ((y*(2-roots[1])**e)**511).red(4)!=R(1)
    print("Full signatures and 40 dyadic tests passed")


@lru_cache(None)
def trace_power(i):
    x=roots[1]**i
    t=R(0)
    for _ in range(9):
        t+=x
        x*=x
    assert not any(t.red(2)[1:])
    return t[0]%2


@lru_cache(None)
def local(u):
    # For units write u^511=1+2a. The final coordinate makes the
    # trace of the high bits additive under a*b = a+b+2ab (mod 4).
    z=u**511-1
    assert not any(z.red(2))
    a=[x//2 for x in z]
    e=sum((x//2)*trace_power(i) for i,x in enumerate(a))
    e+=sum(x*a[j]*trace_power(i+j) for i,x in enumerate(a) for j in range(i))
    return [x%2 for x in a]+[e%2]


def curve(ids,c):
    a,b,d,f=[roots[i] for i in ids]
    u=R(1)
    for z in (a,b,d,f):
        u*=1+c*z
    return a,f,u*(a-b)*(f-d),u*(a-d)*(f-b),u*(f-b)*(f-d)


def check_descent(ids,c,values,rk):
    _,_,r,s,_=curve(ids,c)
    # The local image is spanned by unit pairs. This forces both
    # valuations at two even, eliminating 2 from the global basis.
    basis=units+[2-roots[1]]
    columns=[[0]*9+local(z)+[0]*10 for z in basis]
    columns+=[[0]*19+local(z) for z in basis]
    for h,j in enumerate(unit_ids):
        signed=signs(j)+[0]
        a,b,d,f=[min(i*j%27,-i*j%27) for i in ids]
        U=sum(c==1 and v>9 or c==-1 and v<5 for v in (a,b,d,f))%2
        # Sign bits of r, s, s-r. The cosine decreases.
        hr=U^(a>b)^(f>d)
        hs=U^(a>d)^(f>b)
        diff=U^(b>d)^(f>a)
        for i,x in enumerate(signed):
            columns[i][h]=x*int(not hr or diff)
            columns[i+10][h]=x*int(hr or hs)
    locals_=[]
    for code in values:
        X=R([(code>>k)&7 for k in reversed(range(0,27,3))])
        assert not any(local(X*(X-r)*(X-s)))
        locals_.append([0]*9+local(X)+local(X-r))
    assert rank(locals_,2)==11
    dim=31-rank(columns+locals_,2)
    print(ids,c,"descent dimension",dim)
    assert dim==rk+2


def formal(x,a,b,k):
    # y^2=x^3+a*x^2+b*x. Obtain a square root directly modulo 25.
    f=x*(x*x+a*x+b)
    n=5**9
    y=f**((n+3)//8)
    if (y*y-f).red(5)!=R(0):
        y=2*y
    assert (y*y-f).red(5)==R(0)
    y+=(f-y*y)*(2*y).inv()
    assert y*y==f
    @lru_cache(None)
    def psi(m):
        if m<3:
            return [R(0),R(1),2*y][m]
        if m==3:
            return 3*x**4+4*a*x**3+6*b*x*x-b*b
        if m==4:
            return 2*y*(2*x**6+4*a*x**5+10*b*x**4-10*b*b*x*x-4*a*b*b*x-2*b**3)
        j=m//2
        if m%2:
            return psi(j+2)*psi(j)**3-psi(j-1)*psi(j+1)**3
        return psi(j)*(psi(j+2)*psi(j-1)**2-psi(j-2)*psi(j+1)**2)*(2*y).inv()
    phi=x*psi(k)**2-psi(k-1)*psi(k+1)
    omega=(psi(k+2)*psi(k-1)**2-psi(k-2)*psi(k+1)**2)*(4*y).inv()
    v=-phi*psi(k)*omega.inv()
    assert v.red(5)==R(0)
    return [i//5 for i in v],y


def check_logs(ids,c,orders,rk):
    a,f,r,s,M=curve(ids,c)
    centers=[99,2,-2,0,1,-1] if c==0 else [-c,c,0,99,2,-2]
    logs=[]
    tangents=[]
    for z,k in zip(centers,orders):
        if z==99:
            x,dx=M,M*(f-a)
        else:
            x=M*(z-a)*(z-f).inv()
            dx=M*(a-f)*(z-f).inv()**2
        l,y=formal(x,-r-s,r*s,k)
        logs.append(l)
        tangents.append(dx*(2*y).inv())
    space=logs[:rk]
    assert rank(space,5)==rk
    dims=[rank(space+[v,w],5) for v,w in zip(logs,tangents)]
    print(ids,c,"local dimensions",dims)
    assert dims==[rk+1]*rk+[rk+2]*(6-rk)


data=[
    ([1,2,4,11],-1,1,[2036,162880,488640,97728,162880,488640]),
    ([1,2,4,8],0,3,[244004,244004,122002,122002,244004,122002]),
    ([1,2,4,8],1,1,[122002,244004,122002,244004,244004,122002])
]
blob=Path(__file__).with_name('twenty-seven.gp').read_text().split("inputs=[")[1].split("];")[0]
abscissas=list(map(int,re.findall(r'\d+',blob)))
assert len(abscissas)==33
roots=elements()
dyadic()
for i,(ids,c,rk,_) in enumerate(data):
    check_descent(ids,c,abscissas[i*11:i*11+11],rk)
mod=25
roots=elements()
for ids,c,rk,orders in data:
    check_logs(ids,c,orders,rk)
