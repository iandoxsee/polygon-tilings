"""Seven-row certificate and coset tests for leaf7.md. Standard Python 3.10+."""
from functools import cache
from math import gcd, lcm, isqrt
from fractions import Fraction

I=(1,0,0,1)
N=(-1,0,0,1)
W=(0,2,1,0)
R=(1,-1,1,0)
T=(1,-1,0,1)
D=(2,0,0,1)
A=(2,-2,1,0)
B=(-1,1,0,1)
cert=[(3,(0,1,-1,1)),(4,(0,1,-1,1)),(4,(1,-1,-1,0)),
      (5,(0,1,1,0)),(5,(1,-1,-1,0)),(8,(0,1,-1,1)),(8,(2,-1,-1,0))]

def mul(m,n):
    a,b,c,d=m
    x,y,z,w=n
    return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w

def norm(v):
    g=gcd(*v)
    if next(k for k in v if k)<0:g=-g
    return tuple(a//g for a in v)

def verify():
    f=set()
    errors=set()
    G=set()
    def emit(t,only_D=False):
        u,v=norm(t[:2]),norm(t[2:])
        w=Fraction(gcd(*t[:2]),gcd(*t[2:]))
        if u>v:u,v,w=v,u,14/w
        if only_D:
            errors.symmetric_difference_update([(u,v)])
            return
        while w.numerator%2==0:
            w/=2
            errors.symmetric_difference_update([(u,v)])
        while w.denominator%2==0:
            w*=2
            errors.symmetric_difference_update([(u,v)])
        f.symmetric_difference_update([(u,v,w)])
    def F(z,m):
        if z==7:return emit(mul(W,m))
        if z>3:return F(7-z,mul(N,m))
        if z==0:return emit(m)
        if z==1:
            emit(mul(A,m))
            emit(mul(B,m),True)
        if z==2:return F(1,mul(W,m))
        if z==3:G.symmetric_difference_update([min(norm(m),norm(mul(W,m)))])
    for z,m in cert:
        a,b,c,d=m
        assert abs(a*d-b*c)==1
        if z==8:
            for j in range(8):F(j,m)
        else:
            for t in (I,D,T,R):
                a,b,c,d=t
                F((a*z+b)*pow(c*z+d,-1,7)%7,mul(t,m))
    assert not G
    leaf=(1,-2)
    assert [(u,v,w) for u,v,w in f if leaf in (u,v)]==[((0,1),leaf,Fraction(7))]
    assert [e for e in errors if leaf in e]==[(leaf,(1,-1))]
    pairs=sorted({(u,v) for u,v,w in f})
    points=sorted({u for e in pairs+list(errors) for u in e})
    assert pairs[0]==((0,1),leaf)
    assert (len(f),len(errors),len(pairs),len(points))==(16,12,12,12)
    assert all(abs(a*d-b*c)<=11 for a,b in points for c,d in points)
    return pairs,points

pairs,points=verify()

@cache
def order4(p):
    k,x=1,4%p
    while x!=1:k,x=k+1,4*x%p
    return k

def index(p,others):
    d=order4(p)
    return (p-1)//d*gcd(d,lcm(*(order4(r) for r in others)))

def reduce_row(t,base):
    while t and t.bit_length() in base:t^=base[t.bit_length()]
    return t

@cache
def passes(p,h):
    assert (p-1)%h==0
    if p<=11 or (p-1)//h<2:return False
    for g in range(2,p):
        logs={pow(g,i,p):i%h for i in range(p-1)}
        if len(logs)==p-1:break
    base={}
    for a in range(p):
        values={w:(w[0]*a+w[1])%p for w in points}
        if 0 in values.values():continue
        row=sum(1<<(i*h+(logs[values[u]]-logs[values[v]])%h)
                for i,(u,v) in enumerate(pairs))
        t=reduce_row(row,base)
        if t:
            base[t.bit_length()]=t
            if t.bit_length()<=h and all(not reduce_row(1^(1<<j),base) for j in range(1,h)):
                return True
    return False

def detect(m):
    js=[j for j in range(m//4+1,m//2+1) if gcd(j,m)==1]
    seen={}
    for x in range(1,m):
        b=sum(j*x*t//m for j in js for t in (1,2,7,14))%2
        if seen.setdefault(gcd(x,m),b)!=b:return True
    return False

if __name__=='__main__':
    assert __debug__
    print('Symbolic check passed.',pairs)
    ps=[p for p in range(3,2001,2) if p!=7 and all(p%d for d in range(2,isqrt(p)+1))]
    good=[p for p in ps if passes(p,index(p,()))]
    print('prime support successes',len(good),'of',len(ps),good[:15])
    elem=[(p,r) for p in ps if p<=500 for r in ps if r<p]
    more=[(p,r) for p,r in elem if passes(p,index(p,(r,))) or passes(r,index(r,(p,)))]
    print('two-prime successes',len(more),'of',len(elem))
    assert all(detect(p*r) for p,r in more[:40])
