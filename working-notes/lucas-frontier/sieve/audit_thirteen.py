"""Independent checks for thirteen.md. Python 3, no packages.
Reuses the local abscissas and reduction multipliers in the GP certificate.
The residue-unit arithmetic, linear algebra and formal points are independent.
"""
from functools import lru_cache
from pathlib import Path
import re

g = 6
coeffs = [-1,3,6,-4,-5,1]
unit_ids = list(range(1,7))
sine_ids = list(range(3,13,2))
mod = 8

class R(tuple):
    def __new__(cls, a):
        if isinstance(a, (tuple, list)):
            return tuple.__new__(cls, [n % mod if mod else n for n in a])
        return tuple.__new__(cls, [a % mod if mod else a] + [0]*(g-1))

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
        assert mod==49
        a = self**(7*(7**6-1)-1)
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
    roots=[R(2),R([0,1]+[0]*4)]
    for _ in range(2,7):
        roots.append(roots[-1]*roots[1]-roots[-2])
    return roots


def signs(j):
    return [1]+[(r*j//13)%2 for r in sine_ids]


def word(i):
    return [(i>>k)&1 for k in range(6)]


def dyadic():
    global units
    units=[R(-1)]+[sum(roots[1:r//2+1],R(1)) for r in sine_ids]
    mapping={}
    for i in range(64):
        bits=word(i)
        key=tuple(sum(u*v for u,v in zip(bits,signs(j)))%2 for j in unit_ids)
        mapping[key]=i
    assert len(mapping)==64
    for i in range(64):
        y=R(1)
        for bit,x in zip(word(i),units):
            if bit:
                y=y*x
        assert ((y**63).red(4)==R(1))==(i==0)
    print("Full signatures and 64 dyadic tests passed")


@lru_cache(None)
def trace_power(i):
    x=roots[1]**i
    t=R(0)
    for _ in range(6):
        t+=x
        x*=x
    assert not any(t.red(2)[1:])
    return t[0]%2


@lru_cache(None)
def local(u):
    # For units write u^63=1+2a. The final coordinate makes the
    # trace of the high bits additive under a*b = a+b+2ab (mod 4).
    z=u**63-1
    assert not any(z.red(2))
    a=[x//2 for x in z]
    e=sum((x//2)*trace_power(i) for i,x in enumerate(a))
    e+=sum(x*a[j]*trace_power(i+j) for i,x in enumerate(a) for j in range(i))
    return [x%2 for x in a]+[e%2]


def curve(ids,c):
    a,b,d,f=[roots[i] for i in ids]
    u=R(1)
    for z in (a,b,d,f):
        u*=(-3-2*z if c==2 else z if c==3 else 1+c*z)
    return a,f,u*(a-b)*(f-d),u*(a-d)*(f-b),u*(f-b)*(f-d)


def check_descent(ids,c,values,rk):
    _,_,r,s,_=curve(ids,c)
    # The local image is spanned by unit pairs. This forces both
    # valuations at two even, eliminating 2 from the global basis.
    basis=units+[2-roots[1]]
    columns=[[0]*6+local(z)+[0]*7 for z in basis]
    columns+=[[0]*13+local(z) for z in basis]
    for h,j in enumerate(unit_ids):
        signed=signs(j)+[0]
        a,b,d,f=[min(i*j%13,-i*j%13) for i in ids]
        U=sum((c==1 and v>=5) or (c==-1 and v<=2) or (c==2 and v<=5) or (c==3 and v>=4) for v in (a,b,d,f))%2
        # Sign bits of r, s, s-r. The cosine decreases.
        hr=U^(a>b)^(f>d)
        hs=U^(a>d)^(f>b)
        diff=U^(b>d)^(f>a)
        for i,x in enumerate(signed):
            columns[i][h]=x*int(not hr or diff)
            columns[i+7][h]=x*int(hr or hs)
    locals_=[]
    for code in values:
        X=R([(code>>k)&7 for k in reversed(range(0,18,3))])
        assert not any(local(X*(X-r)*(X-s)))
        locals_.append([0]*6+local(X)+local(X-r))
    assert rank(locals_,2)==8
    dim=22-rank(columns+locals_,2)
    print(ids,c,"descent dimension",dim)
    assert dim==rk+2


def formal(x,a,b,k):
    # y^2=x^3+a*x^2+b*x. Square root modulo 7 then Hensel lift.
    f=x*(x*x+a*x+b)
    d=7**6-1
    while d%2==0:
        d//=2
    g0=roots[1]
    assert (g0**((7**6-1)//2)+1).red(7)==R(0)
    y=f**((d+1)//2)
    h=g0**d
    for _ in range((7**6-1)//d):
        if (y*y-f).red(7)==R(0):
            break
        y*=h
    assert (y*y-f).red(7)==R(0)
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
    assert v.red(7)==R(0)
    return [i//7 for i in v],y


def check_logs(ids,c,centers,rk):
    a,f,r,s,M=curve(ids,c)
    logs=[]
    tangents=[]
    reps=centers+[t for t in (0,1,-1,2,-2,3,-3,99) if t not in centers and not(t==2 and c==2)]
    assert len(reps)==8
    for z in reps:
        if z==99:
            x,dx=M,M*(f-a)
        else:
            if z==-1.5:
                z=-3*R(2).inv()
            x=M*(z-a)*(z-f).inv()
            dx=M*(a-f)*(z-f).inv()**2
        l,y=formal(x,-r-s,r*s,58654)
        logs.append(l)
        tangents.append(dx*(2*y).inv())
    space=logs[:len(centers)]
    if abs(c)==1:
        x=M*(-roots[1]-roots[2]+(c==1)*roots[3]-roots[5])
        space.append(formal(x,-r-s,r*s,58654)[0])
    assert rank(space,7)==rk
    dims=[rank(space+[v,w],7) for v,w in zip(logs,tangents)]
    print(ids,c,"local dimensions",dims)
    assert dims==[rk+1]*len(centers)+[rk+2]*(8-len(centers))


data=[(-1,2,[1]),(0,2,[99,2,-2]),(1,2,[-1]),(2,1,[-1.5]),(3,1,[0])]
ids=[1,2,3,4]
# Exact global ordinates in ascending powers of eta_1. The first
# entries match the listed centers and the extra entries use auxiliary X.
ys={
  -1:[[-157,-260,189,267,-42,-60], [43,-156,-6,134,-4,-26]],
  0:[[-11,-17,14,15,-3,-3], [-468,-536,577,530,-139,-113], [52,-188,-181,326,37,-77]],
  1:[[-3,12,31,1,-22,-8],[2,-36,3,34,-1,-7]],
  2:[[-937,3285,8634,-103,-5877,-2085]],
  3:[[7,-33,-21,43,9,-12]]
}
mod=0
roots=elements()
for c,rk,centers in data:
    a,f,r,s,M=curve(ids,c)
    xs=[]
    for z in centers:
        top,bot={99:(1,0),-1.5:(-3,2)}.get(z,(z,1))
        xs.append((M*(top-bot*a),top-bot*f))
    if abs(c)==1:
        xs.append((M*(-roots[1]-roots[2]+(c==1)*roots[3]-roots[5]),R(1)))
    assert len(xs)==len(ys[c])
    for (x,h),y in zip(xs,ys[c]):
        assert R(y)**2*h**3 == x*(x-r*h)*(x-s*h) != R(0)
print("Nine global points verified over the integer ring")
mod=8
blob=Path(__file__).with_name('thirteen.gp').read_text().split("inputs=[")[1].split("];")[0]
abscissas=list(map(int,re.findall(r'\d+',blob)))
assert len(abscissas)==40
roots=elements()
dyadic()
for i,(c,rk,_) in enumerate(data):
    check_descent(ids,c,abscissas[i*8:i*8+8],rk)
mod=49
roots=elements()
for c,rk,centers in data:
    check_logs(ids,c,centers,rk)
