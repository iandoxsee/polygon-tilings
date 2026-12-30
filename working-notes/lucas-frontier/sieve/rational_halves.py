"""Binary descent test for four conjugates at a prime conductor."""
from itertools import combinations
from math import gcd
from functools import lru_cache
from sys import argv

def vector(rows):
    basis={}
    def reduce(x):
        y=0
        while x and (i:=x.bit_length()) in basis:
            a,b=basis[i]
            x^=a
            y^=b
        return x,y
    for a,b in rows:
        x,y=reduce(a)
        if x:basis[x.bit_length()]=x,b^y
        else:assert b==y
    def solve(x):
        r,y=reduce(x)
        return None if r else y
    return solve

def check(p):
    d=p//2
    def ix(i):return min(i%p,-i%p)
    f2=len({ix(pow(2,i,p)) for i in range(d)})
    # eta polynomials and minimal polynomial 1+sum eta_i
    E=[0,2];F=3
    for i in range(2,d+1):
        E.append((E[-1]<<1)^E[-2])
        F^=E[-1]
    E[-1]^=F
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            a<<=1
            if a>>d:a^=F
            b>>=1
        return v
    def sq(x):return mul(x,x)
    @lru_cache(None)
    def inv(x):
        if not x:raise ValueError
        a=x
        for _ in range(f2-2):a=mul(sq(a),x)
        if mul(x,sq(a))!=1:raise ValueError
        return sq(a)
    kernel=[]
    rows={}
    for i in range(d):
        x,y=sq(1<<i)^(1<<i),1<<i
        while x and (j:=x.bit_length()) in rows:
            a,b=rows[j];x^=a;y^=b
        if x:rows[x.bit_length()]=x,y
        else:kernel.append(y)
    assert kernel[0]==1 and len(kernel)==d//f2
    solve=vector(rows.values())
    def signs(fn):return sum(int(fn(j))<<(j-1) for j in range(1,d+1))
    units=[]
    v=0
    for r in range(1,p,2):
        x=E[ix(r*((p+1)//2))]
        if r>1:units.append((mul(v,inv(x)),signs(lambda j:(r*j//p)%2)))
        v^=x
    allbits=(1<<d)-1
    # test injectivity of the D matrix, with -1 included
    def rank(rows):
        base={}
        for a in rows:
            while a and (i:=a.bit_length()) in base:a^=base[i]
            if a:base[a.bit_length()]=a
        return len(base)
    units.append((1,allbits))
    def reducer(cols):
        base={}
        def reduce(a):
            v=0
            while a:
                i=a.bit_length()
                if i in base:a^=base[i]
                else:v^=1<<(i-1);a^=1<<(i-1)
            return v
        for a in cols:
            x=reduce(a)
            if x:base[x.bit_length()]=x
        return reduce,len(base)
    test,size=reducer([a^(b<<d) for a,b in units])
    if size!=d:return 'unit rank'
    for c in [0,1,-1,2,3]:
        x=E[1]
        y=0 if c==0 else sq(x) if c==2 else mul(1^x^(sq(x) if c<0 else 0),inv(1^sq(x)))
        h=0 if c in [0,2] else signs(lambda j:3*j>p if c>0 else 6*j<p)
        if c==3:y,h=sq(inv(x)),signs(lambda j:4*j>p)
        if c==2 and p in (13,23):
            y^=int(p==23)
            h=signs(lambda j:j<=(5 if p==13 else 6))
        for j in range(d+1):
            for v in [(1<<j)-1,allbits^((1<<j)-1)]:
                for e in [0,1]:
                    if test((y^e)^(v<<d))==0 and ((c==2 and p not in (13,23)) or v!=(h^(allbits if e else 0))):
                        return 'initial '+str(c)
    def run(I,c,shallow):
        a,b,k,f=I
        A,B,C,H=(E[i] if c in (2,4) else inv(E[i]^(abs(c)==1)) for i in I)
        S=A^B^C^H
        R,T=mul(A^B,H^C),mul(A^C,H^B)
        if shallow:
            try:inv(S)
            except ValueError:return False
            J=solve(S)
            if J==None:return True
            scale=sq(inv(1^J))
            R,T=mul(R,scale),mul(T,scale)
        m,n=solve(R),solve(T)
        impossible=m==None or n==None
        du=su=0
        if abs(c)==1:
            for i in I:
                x=E[i]
                du^=mul(1^x^(sq(x) if c<0 else 0),inv(1^sq(x)))
                su^=signs(lambda j:3*ix(i*j)>p if c>0 else 6*ix(i*j)<p)
        if c in (3,4):
            du=sq(S)
            for i in I:
                su^=signs(lambda j:4*ix(i*j)>p if c==3 else ix(i*j)<=(5 if p==13 else 6))
        def diff(i,j):return mul(E[j],inv(E[i]^E[j]))
        def neg(i,j):return signs(lambda h:ix(i*h)>ix(j*h))
        dr=du^diff(a,b)^diff(f,k)
        dt=du^diff(a,k)^diff(f,b)
        ds=du^diff(k,b)^diff(f,a)
        sr=su^neg(a,b)^neg(f,k)
        st=su^neg(a,k)^neg(f,b)
        ss=su^neg(k,b)^neg(f,a)
        # e=0,r,t. Negative Kummer sign impossible at smallest root.
        # Combine both local vectors with the forced sign at the smallest root.
        def pair(x,y,v,w):
            mask=(v&~sr&~st)|(w&sr&ss)|((v^w)&st&~ss)
            return x^(y<<d)^(mask<<(2*d))
        red,size=reducer([pair(x,0,v,0) for x,v in units]+[pair(0,x,0,v) for x,v in units])
        if size!=2*d:return False
        def obs(r,t,i,j):
            x=(r^t^mul(sq(i),dr)^mul(sq(j),dt))
            y=(t^mul(sq(i),1^dr)^mul(sq(i^j),1^ds))
            return red(pair(x,y,0,0))
        torsion=[obs(0,0,k,0) for k in kernel]+[obs(0,0,0,k) for k in kernel]
        assert torsion[0]==torsion[len(kernel)]==0
        if len(kernel)>1:
            try:q=inv(S)
            except ValueError:return False
            L=mul(A^B,q);N=mul(A^C,q)
            cr,ct=sq(L)^L,sq(N)^N
            extra=[obs(mul(cr,e),mul(ct,e),mul(L,e),mul(N,e)) for e in kernel]
            assert extra[0]==0
        else:extra=[]
        both=torsion+extra
        if not shallow and rank(both)!=3*(len(kernel)-1):return False
        span=both if shallow else torsion
        return impossible or rank(span+[obs(R,T,m,n)])>rank(span)
    return ' '.join(str(next((i for i,I in enumerate(combinations(range(1,min(d,8)+1),4),1) if run(I,c,h)),'-')) for c in ([2,0,1,-1,3]+([4] if p in (13,23) else [])) for h in ([False,True] if c!=0 else [False]))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for p in (range(11,int(argv[1])+1,2) if len(argv)==2 else map(int,argv[1:])):
        if all(p%i for i in range(2,int(p**.5)+1)):
            print(p,check(p),flush=True)
