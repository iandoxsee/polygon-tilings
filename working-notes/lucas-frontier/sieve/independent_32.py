"""Independent arithmetic audit for thirty-two.md. Python 3, standard library.

The dyadic test classifies squares by direct reduction modulo u^9.
The mod-25 test uses Jacobian coordinates up to the first multiple
reducing to infinity, independently of the division-polynomial code.
"""
from fractions import Fraction as Fr
from itertools import product
from math import prod

assert __debug__


class K(tuple):
    def __new__(cls,*v):
        return tuple.__new__(cls,v+(0,)*(4-len(v)))
    def __add__(x,y):
        if not isinstance(y,K): y=K(y)
        return K(*(x[j]+y[j] for j in range(4)))
    __radd__=__add__
    def __neg__(x): return K(*(-c for c in x))
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return -x+y

    def __mul__(x,y):
        if not isinstance(y,K): return K(*(j*y for j in x))
        A,B,C,D=x
        a,b,c,d=y
        h4=B*d+C*c+D*b
        h5=C*d+D*c
        h6=D*d
        return K(A*a-2*h4-8*h6,
                 A*b+B*a-2*h5,
                 A*c+B*b+C*a+4*h4+14*h6,
                 A*d+B*c+C*b+D*a+4*h5)
    __rmul__=__mul__
    def __pow__(x,n):
        assert n>=0
        a=K(1)
        while n:
            if n%2:a=a*x
            n//=2
            x=x*x
        return a
    def __mod__(x,m):
        return K(*(j.numerator*pow(j.denominator,-1,m)%m for j in x))


u=K(0,1)
ui=2*u-Fr(1,2)*u**3
assert u*ui==K(1) and u**4-4*u**2+2==K()
u3=u**3-3*u
xi=[u,-u,u3,-u3]
units=[x+1 for x in xi]
assert prod(units)==K(-1)
TH=[u**2+Fr(1,2)*u**3, u**2-Fr(1,2)*u**3,
    4-5*u-u**2+Fr(3,2)*u**3, 4+5*u-u**2-Fr(3,2)*u**3]
c,a,b,d=TH
assert len(set(TH))==4
assert all(any((2+z)*h==K(1) for z in xi) for h in TH)
assert all(any(4-z*z==z2*z2 for z2 in xi) for z in xi)
T=2*(1-c)
assert T*(a-1)*(b-1)*(d-1)==K(1)
# The norm from K is a product of the evaluations at the four roots of its minimal polynomial.
def norm(z):
    return prod(sum(z[j]*v**j for j in range(4)) for v in xi)


def chart(r):
    return r**4-4*r**2+2


def signat(z,root):
    # Enclose each power of the root using the rational interval
    # between the center and its two 10^-5 neighbors.
    l,h=Fr(root-1,100000),Fr(root+1,100000)
    assert chart(l)*chart(h)<0 and l*h>0
    lo=hi=0
    for j,v in enumerate(z):
        lo+=min(v*l**j,v*h**j)
        hi+=max(v*l**j,v*h**j)
    assert lo>0 or hi<0
    return int(hi<0)


places=[-184776,-76537,76537,184776]
def signs(z):
    return tuple(signat(z,j) for j in places)


# O/(u^9) = O/(4u) in these coordinates since (u)^4=(2).
def red(z):
    assert all(x.denominator==1 for x in z)
    return K(*(int(v)%m for v,m in zip(z,(8,4,4,4))))


squares={red(K(i,j,k,l)**2) for i,j,k,l in product(range(1,8,2),range(4),range(4),range(4))}
assert len(squares)==8


def local(z):
    assert z!=K()
    while any(v.denominator!=1 for v in z):
        assert all((v.denominator & (v.denominator-1))==0 for v in z)
        z=z*4
    k=0
    while not z[0]%2:
        z=z*ui
        k+=1
    return (k%2,min(red(red(z)*s) for s in squares))


def products(seq):
    ans=[(K(1),K(1))]
    for x,y in seq:
        ans+= [(a*x,b*y) for a,b in ans]
    return {(local(x),local(y)) for x,y in ans}


dyadic=[
 [K(6,3,Fr(31,4),4),K(-18,32,-24,8),K(128,-160,168,-208),
  K(36,-53,-190,193),K(-16,34,23,-16),K(-72,-29,-106,89)],
 [K(Fr(-23,2),-13,Fr(9,2),4),K(128,-160,168,-208),K(27,-34,5,24),
  K(-10,-50,-30,-16),K(2,4,Fr(-21,2),-8),K(-2,16,-3,16)]
]


def rank(twist):
    t=K(1) if not twist else T
    r,s=t*(a-b),t*(a-d)
    for factor in (r,s,s-r):
        n=abs(norm(factor)[0])
        assert n
        assert all((j&(j-1))==0 for j in (n.numerator,n.denominator))
    basis=units+[u]
    glob=[prod((basis[j] for j in range(5) if i>>j&1),start=K(1)) for i in range(32)]
    assert {sum(2**j*k for j,k in enumerate(signs(x))) for x in glob[:16]}==set(range(16))
    at_real=[]
    for place in places:
        sr,ss,dif=(signat(y,place) for y in (r,s,s-r))
        # Order the three actual roots by their pairwise differences.
        # Between the two smallest, the leftmost root gives the only + sign.
        left='s' if ss and dif else ('r' if sr else '0')
        at_real.append({(0,0),(int(left!='0'),int(left!='r'))})
    basis_images=[]
    for x in dyadic[twist]:
        assert local(x*(x-r)*(x-s))==local(K(1))
        basis_images.append((x,x-r))
    span=products(basis_images)
    assert len(span)==64
    arch={x:signs(x) for x in glob}
    loc={x:local(x) for x in glob}
    passed=[]
    for x,y in product(glob,repeat=2):
        if all((ex,ey) in S for ex,ey,S in zip(arch[x],arch[y],at_real)):
            passed.append((x,y))
    both=[(x,y) for x,y in passed if (loc[x],loc[y]) in span]
    assert len(passed)==64 and len(both)==16
    print("twist",twist,"allowed real signs",at_real)
    print("real survivors",len(passed),"dyadic image size",len(span),"joint survivors",len(both))
    return t,-r-s,r*s


# Good reduction modulo 5. The quartic is irreducible (no root over F25).
def poly_remainder(xs,ys):
    r=list(xs)
    while r and r[-1]%5==0:r.pop()
    while len(r)>=len(ys):
        v=r[-1]*pow(ys[-1],-1,5)
        for j in range(len(ys)):r[len(r)-len(ys)+j]-=v*ys[j]
        while r and r[-1]%5==0:r.pop()
    return r


assert all(poly_remainder([2,0,-4,0,1],[i,j,1]) for i,j in product(range(5),repeat=2))
assert all(poly_remainder([2,0,-4,0,1],[i,1]) for i in range(5))


def inv(a):
    # Euler exponent of the unit group of the length-two unramified ring.
    a=a%25
    b=K(1)
    t=(625-1)*625-1
    while t:
        if t%2:b=b*a%25
        t//=2
        a=a*a%25
    return b


sqr={}
for w in product(range(5),repeat=4):
    x=K(*w)
    if x!=K():assert x*inv(x)%25==K(1)
    sqr.setdefault(x*x%5,[]).append(x)


def proj_log(point,M,A,B):
    # Compute the first multiple k reducing to infinity, in Jacobian coordinates
    # satisfying X/Z^2=x, Y/Z^3=y. Then use the formal group to multiply
    # the leading parameter by M/k.
    x,y=(z%25 for z in point)
    assert (y*y-x*(x*x+A*x+B))%25==K()
    assert y%5!=K()
    # Start with one doubling.
    D=2*y
    C=3*x*x+2*A*x+B
    X=(C*C-(2*x+A)*D*D)%25
    Y=(C*(x*D*D-X)-y*D**3)%25
    Z=D%25
    k=2
    while Z%5!=K():
        assert (Y*Y-X*(X*X+A*X*Z**2+B*Z**4))%25==K()
        k+=1
        assert k<=M
        H=(x*Z**2-X)%25
        R=(y*Z**3-Y)%25
        assert H%5!=K() or R%5!=K()
        Z1=Z*H%25
        X1=(R*R-A*Z1**2-H*H*(X+x*Z**2))%25
        Y1=(R*(X*H**2-X1)-Y*H**3)%25
        X,Y,Z=X1,Y1,Z1
    assert X%5!=K() and Y%5!=K()
    assert (Y*Y-X**3)%25==K() and M%k==0
    param=(-X*Z*inv(Y))%25
    return K(*(int(v)//5 for v in param))*(M//k)%5


def disks(twist):
    T,A,B=rank(twist)
    M=[644,608][twist]
    assert (B*(A*A-4*B)*T)%5!=K() and M%5!=0
    # Count the entire reduced curve independently of the supplied multiplier.
    order=1
    for coords in product(range(5),repeat=4):
        x=K(*coords)
        y2=x*(x*x+A*x+B)%5
        order+=len(sqr.get(y2,()))
    print("Group order at 5",order)
    assert order==M
    gs=[[(K(0,-7,0,2),K(-12,6,4,-2)),(a-Fr(1,4),K(-1,2,1,-1)*Fr(1,8))],
        [(T*(a-1),T),(K(5,6,-1,-2),K(15,21,-3,-7))]][twist]
    assert all(y*y==x*(x*x+A*x+B) for x,y in gs)
    v,w=(proj_log(pt,M,A,B) for pt in gs)
    W={(i*v+j*w)%5 for i,j in product(range(5),repeat=2)}
    assert len(W)==25
    assert not any((T*z*z)%5==K(j) for z in W if z!=K() for j in range(5))
    print("logs",v,w)
    survivors=[]
    disc_count=0
    for x0 in range(5):
        args=[((e+x0)*(e-1 if twist else 1))%5 for e in TH]
        assert K() not in args
        if any(z not in sqr for z in args):
            continue
        x=T*(x0+a)%25
        ordinates=sqr[x*(x*x+A*x+B)%5]
        assert len(ordinates)==2
        for b0 in ordinates:
            disc_count+=1
            delta=M*T*inv(2*b0)%5
            for j in range(5):
                x=T*(x0+5*j+a)%25
                rhs=x*(x*x+A*x+B)%25
                y=(b0+(rhs-b0*b0)*inv(2*b0))%25
                z=proj_log((x,y),M,A,B)
                if j==0:
                    base=z
                assert z==(base+j*delta)%5
                if z in W:
                    assert delta not in W
                    survivors.append((x0+5*j,b0))
    x0=[-Fr(1,4),-1][twist]
    xr=int(x0.numerator*pow(x0.denominator,-1,25))%25
    expect=[gs[1][1],gs[0][1]][twist]
    assert disc_count==[4,6][twist]
    assert len(survivors)==[2,4][twist]
    assert {x for x,y in survivors}==[{6},{20,24}][twist]
    assert {(x,y) for x,y in survivors if x in {-z*z%25 for z in range(25)}}=={(xr,expect%5),(xr,-expect%5)}
    print("initial disks",disc_count,"survivors",survivors)


if __name__=="__main__":
    for twist in (0,1):disks(twist)
