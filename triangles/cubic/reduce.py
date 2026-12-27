"""Integer certificates for the cubic length test. Python 3, standard library.

No floating point, external arithmetic library, unverified tables or randomness.
See proof.md for the angle error estimates and the Diophantine reduction.
"""
from math import isqrt
if not __debug__: raise RuntimeError('unoptimized Python required')

# Dyadic intervals, outward rounded.  Pair operations below use intervals
# (a,b) to represent [a/D, b/D].
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    p=[a*b for a in x for b in y]
    return (min(p)//D,-((-max(p))//D))
def scale(x,r):
    return (x[0]*r,x[1]*r) if r>=0 else (x[1]*r,x[0]*r)
def prod(z,w):
    a,b=z
    c,d=w
    return add(mul(a,c),scale(mul(b,d),-1)),add(mul(a,d),mul(b,c))
def power(z,n):
    if n==1:return z
    t=power(z,n//2)
    t=prod(t,t)
    return prod(t,z) if n%2 else t

def atan_small(num,den,bits):
    # 0 <= num/den <= 2**(-bits).
    assert 0<=num<<bits<=den
    t=num*D//den
    u=t*t//D
    s=0
    for i in range(P//(2*bits)+2):
        s += (-1 if i%2 else 1)*(t//(2*i+1))
        t=t*u//D
        if not t:break
    return s

def setup(bits):
    global P,D,ONE,b,b2,conj_der,PI,TABLE,BASE,ERROR
    P=bits
    D=1<<P
    ONE=(D,D)
    ERROR=1<<40
    # f=x^3-x^2+1. Real root a is unique in (-1,0).
    l,r=-D,0
    while r-l>1:
        t=(l+r)//2
        if (t-D)*t*t+D**3<0:l=t
        else:r=t
    a=l,r
    # b is the root with positive imaginary part. |b|^2=a^2-a.
    x=(D-r)//2,(D-l+1)//2
    y2=add(add(mul(a,a),scale(a,-1)),scale(mul(x,x),-1))
    b=x,(isqrt(y2[0]*D),1+isqrt(y2[1]*D))
    b2=prod(b,b)
    conj_der=add(scale(b2[0],3),scale(b[0],-2)),add(scale(b2[1],-3),scale(b[1],2))
    PI=16*atan_small(1,5,2)-4*atan_small(1,239,7)
    assert 3*D<PI<4*D
    BASE=1<<10
    TABLE=[atan_small(j,BASE,1) if 2*j<=BASE else
           PI//4-atan_small(BASE-j,BASE+j,1) for j in range(BASE+1)]

def phase(z):
    # Integer approximation to D arg(z)/pi, up to multiples of 2D.
    (x,u),(y,v)=z
    assert max(abs(x),abs(y))>0
    assert ((u-x+v-y)<<(P-30))<=max(abs(x),abs(y))
    big,small=max(abs(x),abs(y)),min(abs(x),abs(y))
    j=BASE*small//big
    w=TABLE[j]+atan_small(BASE*small-j*big,BASE*big+j*small,10)
    if abs(x)<abs(y):w=PI//2-w
    if x<0:w=PI-w
    if y<0:w=-w
    return w*D//PI

def close(x,q):
    r=x%q
    return min(r,q-r)

class Test:
    def __init__(self,max_m,B,E,factor=6):
        self.top=max_m
        self.calls=self.hits=0
        self.tau=phase(b)
        self.err=(max_m+1)*ERROR+D//10**B+1
        assert 10**(B+factor)*100**E<115**E
        # Choose p/q by continued fractions and check the exact residual.
        x,y=self.tau,D
        p0,q0,p,q=1,0,0,1
        # tau in (0,1), so initial convergent 0/1
        while q<max_m*10**6:
            d,r=divmod(y,x)
            x,y=r,x
            p0,q0,p,q=p,q,p0+d*p,q0+d*q
        self.q=q
        self.inv=pow(p,-1,q)
        self.cut=max_m*abs(q*self.tau-p*D)+q*self.err
        assert self.cut<D//2
        print('m <=',max_m,'B =',B,'E =',E,flush=True)
        print('p/q =',p,'/',q,'cut*1e6/D <=',1+self.cut*10**6//D,flush=True)
    def check(self,mu,start,label):
        self.calls+=1
        k=(self.q*mu+D//2)//D
        if abs(self.q*mu-k*D)>self.cut:return
        m=k*self.inv%self.q
        if not start<=m<=self.top:return
        self.hits+=1
        assert close(m*self.tau-mu,D)>self.err,(m,label)
    def report(self):
        print(self.calls,'tests,',self.hits,'residues required direct verification',flush=True)

def run(bits,max_m,B,E,last):
    setup(bits)
    t=Test(max_m,B,E)
    t.check(0,5,'homogeneous')
    for delta in range(1,E):
        x,y=power(b,delta)
        for sign in (1,-1):
            t.check(phase((add(x,scale(ONE,sign)),y)),delta+5,(delta,sign))
    t.report()
    if not last:return
    # U=(x,y), det(U,c_b)=(x-(b^2-1)y)/f'(b).
    # Multiply by |f'(b)|^2, which does not affect its argument.
    c1=conj_der
    c2=prod((add(ONE,scale(b2[0],-1)),scale(b2[1],-1)),conj_der)
    points=[(1,0),(1,0),(0,1)]
    for i in range(3,E):
        points.append(tuple(u-v for u,v in zip(points[-1],points[-3])))
    def verify(x,y):
        z=(add(scale(c1[0],x),scale(c2[0],y)),add(scale(c1[1],x),scale(c2[1],y)))
        t.check(D//2-phase(z),max(i+5,(E+2)//3),(x,y))
    for i,(x,y) in enumerate(points):
        if i==1:continue
        verify(x,y)
        for j,(u,v) in enumerate(points[:i]):
            if j==1:continue
            verify(x-u,y-v)
            verify(x+u,y+v)
    t.report()

if __name__=='__main__':
    run(900,10**100,112,2000,False)
    run(400,10**35,50,940,True)
