"""A contracted two-orbit calculation at 607. Python 3.10+, no dependencies."""
from random import Random
from functools import cache
from math import prod, isqrt

p=607;d=303;r=101;g=100
mask=(1<<d)-1; phi=(1<<p)-1
def ix(a):return min(a%p,-a%p)
ids=[ix(pow(2,i,p)) for i in range(d)]
assert len(set(ids))==d
def perm(a,f):
    t=[]
    for j in range(0,len(a),8):
        v=[0]
        for x in a[j:j+8]:
            b=f(x); v += [y^b for y in v]
        t.append(v)
    def apply(x):
        y=0
        for v in t:
            y^=v[x&255];x>>=8
        return y
    return apply
cy=perm(ids,lambda x:(1<<x)^(1<<(p-x)))
back=perm(range(d+1),lambda i:1<<ids.index(i) if i else 0)
def rep(x):
    if x&1:x^=phi
    return back(x)
def rot(x,i):
    i%=d
    return ((x<<i)&mask) ^ (x>>(d-i))
def sq(x):return rot(x,1)
def root(x):return rot(x,-1)
def fold(x):return (x&phi)^(x>>p)
def times_e(x,i):
    z=cy(x)
    return rep(fold((z<<ids[i])^(z<<(p-ids[i]))))
def mul(x,y):
    a,b=cy(x),cy(y); z=0
    while b:
        u=b&-b;z^=a<<(u.bit_length()-1);b^=u
    return rep(fold(z))
@cache
def inv(x):
    a,b,u,v=cy(x),phi,1,0
    assert a
    while a!=1:
        i=a.bit_length()-b.bit_length()
        if i<0:a,b,u,v,i=b,a,v,u,-i
        a^=b<<i;u^=v<<i
    y=rep(u)
    assert mul(x,y)==mask
    return y
def xor(a):
    u=0
    for j in a:u^=j
    return u
def tr(a):
    return sum(((a&(s3<<i)).bit_count()%2)<<i for i in range(3))
s3=mask//7
def lift(a):return a*s3
I=[3*j+i for i in range(2) for j in range(101)]

def point(z):
    pre=[mask]
    for i in I:
        u=pre[-1];pre.append(mul(z,u)^times_e(u,i))
    y=root(pre[-1]);b=inv(pre[-1])
    a=[]
    for j in reversed(range(202)):
        i=I[j]
        a.append(mul(b,pre[j]))
        b=mul(z,b)^times_e(b,i)
    assert b==mask
    a.reverse()
    S=xor(a)
    return y,S,a
def norms(ls):
    return tuple(xor(rot(ls[i],-3*(i%101)) for i in range(a,a+101)) for a in (0,101))
def moving(ls):
    return tuple(x^lift(tr(x)) for x in ls)


def label(z):
    y,S,a=point(z)
    if not S:return
    sqs=[sq(x) for x in a]
    L=[v^times_e(x,i) for v,x,i in zip(sqs,a,I)]
    h=mul(xor(L),inv(sq(S)))
    corr=[l^mul(v,h) for l,v in zip(L,sqs)]
    assert not xor(corr)
    A,B=moving(norms(corr))
    v=inv(mul(y,S))
    tangent=[]
    for j in range(g):
        tangent.append(tr(v)); v=mul(v,z)
    return sum(a<<(3*i) for i,a in enumerate(tangent)), A|(B<<d)

class Space:
    def __init__(self): self.m={}
    def reduce(self,x):
        v=0
        while x and x.bit_length() in self.m:
            a,b=self.m[x.bit_length()]
            x^=a;v^=b
        return x,v
    def add(self,x,y):
        a,b=self.reduce(x)
        if a:self.m[a.bit_length()]=a,b^y
        else:assert b==y
    def get(self,x):
        a,b=self.reduce(x)
        assert not a
        return b
    def __len__(self):return len(self.m)

def columns(seed=607):
    rng=Random(seed)
    T=Space()
    base=None
    for j in range(330):
        col=label(rng.getrandbits(d))
        if not col:continue
        if not base:base=col
        T.add(base[0]^col[0],base[1]^col[1])
    print('tangent',len(T),flush=True)
    assert len(T)==300
    return T


def units():
    U=Space()
    total=0
    for j in range(1,p,2):
        t=1<<ids.index(ix(j*((p+1)//2)))
        digit=mul(total,inv(t))
        sign=sum(((i*j//p)&1)<<k for k,i in enumerate(ids))
        # Norm projection on digits and on the regular real signatures
        U.add(digit^lift(tr(digit)),sign^lift(tr(sign)))
        total^=t
    assert len(U)==300
    twice=U.get(sq(1)^lift(tr(sq(1))))
    prefix=0
    for j in range(d+1):
        if prefix^lift(tr(prefix))==twice:raise AssertionError(j)
        if j<d:prefix|=1<<ids.index(j+1)
    print("moving unit rank",len(U),"twice-odd rejected")
    return U

def isprime(n):
    return n>1 and all(n%q for q in range(2,isqrt(n)+1))

def bridge():
    certs={109:(32779,-153,1,0),7:(3643,31,3,2),47:(20639,109,4,0),
           101:(20639,139,5,1),37:(32779,-121,6,3),127:(3643,-17,7,1),
           83:(3643,-88,9,5)}
    assert set(certs)=={v for v in range(2,2*p//9+1) if isprime(v) and pow(v,202,p)==1}
    cosets=[{i for i in range(1,p) if pow(i,202,p)==pow(w,202,p)} for w in (1,2,4)]
    assert all(len(c)==202 for c in cosets)
    def norm(a,b,c):
        z=[0]*p
        z[0]=a
        for i in cosets[0]:z[i]=b
        for i in cosets[1]:z[i]=c
        ans=[1]+[0]*(p-1)
        for j in (1,2,4):
            v=[0]*p
            for h,u in enumerate(ans):
                if u:
                    for k,w in enumerate(z):
                        v[(h+j*k)%p]+=u*w
            ans=v
        assert len(set(ans[1:]))==1
        return abs(ans[0]-ans[1])
    for h,(l,a,b,c) in certs.items():assert norm(a,b,c)==h*l
    print("cubic norm certificates",sorted(certs))
    for l in sorted({v[0] for v in certs.values()}):
        assert isprime(l) and (l-1)%p==0
        w=next(t for t in range(2,l) if pow(t,p,l)==1)
        roots=[[(pow(w,i,l)+pow(w,-i,l))%l for i in row if i<=d] for row in cosets]
        squares={j*j%l for j in range(1,l)}
        for c in (0,1,-1):
            assert all((1+c*e)%l for row in roots for e in row)
            survivors=[]
            for z in range(l+1):
                def test(v):return ((z-v if z!=l else 1)*(1+c*v))%l in squares
                def ok(row):
                    t=None
                    for v in row:
                        if z==v:continue
                        if t is None:t=test(v)
                        elif t!=test(v):return False
                    return True
                if all(ok(row) for row in roots):
                    assert all(z!=v for row in roots for v in row)
                    assert len({test(v) for row in roots for v in row})==1
                    survivors.append(z)
            assert survivors==([2,l-2,l] if not c else [(-c)%l])
            print("split",l,c,survivors)

def check(U,T):
    for c in (0,1,-1):
        if c:
            L=xor(mul(mask^(1<<i)^(sq(1<<i) if c<0 else 0),inv(mask^sq(1<<i))) for i in I)
            assert not L
        z=mask if c else 0
        y,S,a=point(z)
        assert S==0
        def test(name,key,passes=False):
            labels=T.get(key)
            nA,nB=U.get(labels&mask),U.get(labels>>d)
            mismatch=[]
            for k in range(3):
                ordered=sorted((ids[(i+k)%d], ((nB if i%3 else nA)>>((i-i%3+k)%d))&1) for i in I)
                s=sum(3*j>p if c==1 else 6*j<p if c==-1 else 0 for j,b in ordered)%2
                bits=[b for j,b in ordered]
                mismatch.append(sum(bits[j]!=bits[(j+1)%202] for j in range(s,202,2)))
            print(c,name,mismatch)
            assert (sum(mismatch)==0)==passes
        if c:test('odd',tr(inv(y))*((1<<(3*g))-1)//7)
        else:
            fin=xor(1<<i for i in I)
            test('infinity deep',7<<(3*g-3))
            sols=[j for j in range(8) if lift(j)^sq(lift(j))==fin]
            assert sols==[1,6]
            for j in sols:
                test('infinity shallow '+str(j),tr(inv(mask^lift(j)))<<(3*g-3))
            test('even first',tr(inv(y)),True)
            x=h=0
            for v in a:
                h^=sq(v)^mul(x,v)
                x^=v
            assert not x and root(h)==lift(6)
            for k in [0,7]:
                key=tr(mul(root(h)^lift(k),inv(y)))^(tr(inv(y))<<3)
                test('even second '+str(k),key)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Assertions must be enabled")
    bridge()
    U=units()
    T=columns()
    check(U,T)

