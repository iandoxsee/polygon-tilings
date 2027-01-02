"""Compute first formal logarithms from certified polynomial norm identities."""
from math import comb
from sympy import isprime
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def add(a,b,m=3,k=1):
    c=a.copy()+[0]*max(0,len(b)-len(a))
    for i,x in enumerate(b):c[i]=(c[i]+k*x)%m
    return trim(c)
def mul(a,b,m=3):
    if not a or not b:return []
    n=len(a)+len(b)-1
    if n<64:
        c=[0]*n
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):c[i+j]+=x*y
        return trim([v%m for v in c])
    w=((m*m*min(len(a),len(b))).bit_length()+7)//8
    def pack(a):return int.from_bytes(b''.join(x.to_bytes(w,'little') for x in a),'little')
    z=(pack(a)*pack(b)).to_bytes(w*n,'little')
    return trim([int.from_bytes(z[i:i+w],'little')%m for i in range(0,w*n,w)])
def divide(a,b):
    r=a.copy()
    q=[0]*max(0,len(a)-len(b)+1)
    while len(r)>=len(b):
        j=len(r)-len(b)
        s=q[j]=r[-1]*b[-1]%3
        for i,x in enumerate(b):r[i+j]=(r[i+j]-s*x)%3
        trim(r)
    return q,r

def curve(p):
    assert isprime(p) and p>30
    d=p//2
    return [0]*(d%2)+[(-1)**j*comb(p-1-j,j) for j in range(d,-1,-1)]
def chart(H,a):
    if a is None:return H
    return [sum(comb(j,i)*a**(j-i)*H[j] for j in range(i,len(H))) for i in reversed(range(len(H)))]
def rootpart(f):
    # polynomial part of sqrt(f) at the positive infinity
    h=len(f)//2
    a=[1]
    for i in range(1,h+1):
        a.append((2*(f[-1-i]-sum(a[j]*a[i-j] for j in range(1,i))))%3)
    return a[::-1]
def cf(f,limit):
    # complete quotient (sqrt(f)+r)/s
    a=rootpart(f)
    r,s=[],[1]
    partial=[]
    for _ in range(limit):
        q,_=divide(add(a,r),s)
        partial.append(q)
        r=add(mul(q,s),r,k=-1)
        s,bad=divide(add(f,mul(r,r),k=-1),s)
        assert not bad and s
        if len(s)==1:return partial
    raise ArithmeticError('continued fraction limit reached')
def convergent(q):
    def matrix(lo,hi):
        if hi-lo==1:return (q[lo],[1],[1],[])
        mid=(lo+hi)//2
        a,b,c,d=matrix(lo,mid)
        e,f,g,h=matrix(mid,hi)
        def entry(a,b,c,d):return add(mul(a,c),mul(b,d))
        return entry(a,b,e,g),entry(a,b,f,h),entry(c,d,e,g),entry(c,d,f,h)
    A,_,B,_=matrix(0,len(q))
    return A,B
def direction(H,a,limit):
    f=chart(H,a)
    assert f[-1]==1
    g=len(f)//2-1
    A,B=convergent(cf([x%3 for x in f],limit))
    N=len(A)-1
    assert len(B)==N-g and A[-1]==B[-1]
    R=add(mul(A,A,9),mul([x%9 for x in f],mul(B,B,9),9),9,-1)
    assert R[0]%3 and all(x%3==0 for x in R[1:])
    # 1/sqrt(f*)=f* / sqrt(f*(t^3)) modulo three
    n=2*N+1
    S=[0]*n
    S[0]=1
    for i,x in enumerate(f[::-1][1:],1):S[i]=x%3
    for i in range(1,(n+2)//3):
        if S[i]:
            for j,x in enumerate(reversed(f)):
                if 3*i+j>=n:break
                S[3*i+j]=(S[3*i+j]+S[i]*x)%3
    # independent certificate S^2 f* = 1 to required order
    test=mul(mul(S,S),[x%3 for x in reversed(f)])
    assert test[0]==1 and not any(test[1:n])
    v=[sum((R[i]//3)*S[i+j-g] for i in range(g-j,len(R)))%3 for j in range(g)]
    if a is not None:
        v=[sum(comb(j,k)*a**(j-k)*v[g-1-k] for k in range(j+1))%3 for j in range(g)]
    return N,v
def rank(rows):
    b={}
    for v in rows:
        v=v.copy()
        for i in range(len(v)):
            if v[i]%3:
                if i not in b:
                    b[i]=[x*v[i]%3 for x in v]
                    break
                v=[(x-v[i]*y)%3 for x,y in zip(v,b[i])]
    return len(b)
def test(p,limit=200000):
    H=curve(p)
    g=len(H)//2-1
    rows=[]
    print('p',p,'genus',g,flush=True)
    for a in [None,0,1,2,3,4]:
        if chart(H,a)[-1]!=1:continue
        N,v=direction(H,a,limit)
        rows.append(v)
        print('  x',a if a!=None else 'infinity','N',N,'direction',''.join(map(str,v)),flush=True)
    r=rank(rows)
    ext=rank(rows+[[0]*(g-1)+[1]])
    print('  rows, rank, augmented rank',len(rows),r,ext,flush=True)
    return len(rows),r,ext
if __name__=='__main__':
    for p in [31,37,41,43]:test(p)
