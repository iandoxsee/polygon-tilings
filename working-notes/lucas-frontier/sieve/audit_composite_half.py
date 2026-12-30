"""Composite cyclotomic descent. Ian Doxsee used Astra 6.3 extensively."""
from math import gcd
from sympy import cyclotomic_poly,Poly
from functools import cache
from itertools import combinations

def fold(x,n):return min(x%n,-x%n)
def red(M,x,y=0):
    while x and (k:=x.bit_length()) in M:
        a,b=M[k];x^=a;y^=b
    return x,y
def row(M,x,y=0):
    x,y=red(M,x,y)
    if x:M[x.bit_length()]=x,y
    return y
def certificate(p,q):
    assert 3<=p<q and all(t%i for t in (p,q) for i in range(2,t))
    n=p*q;d=(p-1)*(q-1)//2
    U=[fold(pow(2,i,n),n) for i in range(d)]
    assert len(set(U))==d
    md=int(''.join(str(int(c)%2) for c in Poly(cyclotomic_poly(n)).all_coeffs()),2)
    def norm(x):
        while x.bit_length()>2*d:x ^= md<<(x.bit_length()-1-2*d)
        return x
    @cache
    def inv(x):
        a,b,c,e=x,md,1,0
        while b:
            z=a.bit_length()-b.bit_length()
            if z<0:a,b,c,e,z=b,a,e,c,-z
            a^=b<<z;c^=e<<z
        assert a==1
        return norm(c)
    def mul(x,y):
        z=0
        while x:
            a=x&-x;x^=a;z^=y<<(a.bit_length()-1)
        return norm(z)
    def sq(x):return mul(x,x)
    def Z(j):return norm(1<<(j%n))
    def E(j):return Z(j)^Z(-j)
    M={}
    for i,j in enumerate(U):row(M,E(j),1<<i)
    assert len(M)==d
    def vector(x):
        u,v=red(M,x)
        assert not u
        return v
    def trace(x):return vector(x).bit_count()%2
    def solve(x):
        u=vector(x);s=0;b=0
        for i,j in enumerate(U):
            b^=(u>>i)&1
            if b:s^=E(j)
        assert not b and sq(s)^s==x
        return s
    def bits(f):return sum(1<<i for i,j in enumerate(U) if f(j))
    A=(1<<d)-1
    # independent sign rows and corresponding digits
    mat={}
    row(mat,A,1)
    for t in (p,q,n):
        for v in range(3,t,2):
            if gcd(v,t)>1:continue
            T=n//t
            s=bits(lambda j:v*fold(j,t)//t%2)
            digit=inv(1^Z(T))^inv(1^Z(v*T))
            row(mat,s,digit)
    h=1
    while h<=d and any(red(mat,(1<<i)^(1<<((i+h)%d)))[0] for i in range(d)):h*=2
    print(n,d,'sign rank',len(mat),'period',h,flush=True)
    assert h<=d and d%h==0
    b=gcd(h,d)
    B=[sum(1<<l for l in range(i,d,b)) for i in range(b)]
    # Digit-sign consistency via Hilbert reciprocity.
    def signs(x):
        s=0
        for k,(m,u) in sorted(mat.items()):
            s|=(trace(mul(x,u))^((s&m).bit_count()%2))<<(k-1)
        return s
    # Q == 2 mod 4
    step=(p-1)//2
    v=U[step]
    sig=signs(sq(E(1)^E(v)))
    allowed=[]
    TT=sorted(U)
    for i in range(d+1):
        s=bits(lambda j:j<=TT[i-1]) if i else 0
        diff=s^((s>>step)|((s<<(d-step))&A))^sig
        if all(not (diff&t) or (diff&t)==t for t in B):allowed.append(i)
    print('Q=2 mod4',allowed,flush=True)
    stride=step*h
    if h==1 or step%2:stride*=2
    J=sorted(U[::gcd(stride,d)])
    print('orbit',len(J))
    # z = 0 labels infinity. Other values identify the center.
    def check(labels,z,shallow):
        if len({fold(i,q) for i in labels})<4:return False
        assert all(fold(i,p)==1 for i in labels)
        a,b_,k,f=labels
        D=[E(i) for i in labels]
        V=[(e if z==0 else inv((z%2)^e)) for e in D]
        va,vb,vk,vf=V
        R=mul(va^vb,vf^vk)
        T=mul(va^vk,vf^vb)
        def neg(i,j):return bits(lambda y:fold(i*y,n)>fold(j*y,n))
        tw=0
        if abs(z)==1:
            for i in labels:tw^=bits(lambda y:3*fold(i*y,n)>n if z==-1 else 6*fold(i*y,n)<n)
        nr=tw^neg(a,b_)^neg(f,k)
        nt=tw^neg(a,k)^neg(f,b_)
        ns=tw^neg(a,f)^neg(b_,k)
        least=[A&~(nr|nt),nr&ns,nt&~ns]
        assert sum(least)==A and least[0]^least[1]^least[2]==A
        if any(not(m&t) for m in least for t in B):return False
        # For deep finite centers only, try the trace test alone.
        if not shallow and z!=0:
            return (trace(R),trace(T)) if trace(R)|trace(T) else False
        S=va^vb^vk^vf
        if not S:return False
        b0=solve(S) if shallow else 0
        w=inv(sq(1^b0))
        R=mul(R,w);T=mul(T,w)
        if trace(R)|trace(T):return 'trace'
        i=solve(R);j=solve(T)
        def L(i,j):return mul(E(j),inv(E(i)^E(j)))
        u=S if z==-1 else (S^sq(S)) if z==1 else 0
        Dr=u^L(a,b_)^L(f,k)
        Dt=u^L(a,k)^L(f,b_)
        Ds=u^L(a,f)^L(b_,k)
        x=R^T^mul(sq(i),Dr)^mul(sq(j),Dt)
        y=T^mul(sq(i),Dr^1)^mul(sq(i^j),Ds^1)
        sx,sy=signs(x),signs(y)
        for c,m in enumerate((sx,sy,sx^sy)):
            for ti,t in enumerate(B):
                q0=least[c]&t
                if (m&q0) not in (0,q0):return (c,ti,(m&q0).bit_count(),q0.bit_count())
        return False
    out=[]
    for shallow in [False,True]:
        for z in ([0,-1,1] if shallow else [0,2,-1,1]):
            # A small deterministic search is enough for the listed examples.
            for v in combinations(J[1:11],3):
                h=(1,*v)
                proof=check(h,z,shallow)
                if proof:break
            else:h=None
            out.append(h)
            print(shallow,z,h,proof,flush=True)
    assert not allowed and all(out)
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    for p,q in [(3,23),(5,19),(5,23),(5,47),(7,59),(11,47),(5,131),(7,131)]:certificate(p,q)
