"""Binary descent test for four conjugates at an odd squarefree composite conductor."""
from itertools import combinations
from math import gcd, isqrt
from itertools import islice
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


def trace_poly(n):
    traces=[0,2]
    for _ in range(2,n//2+1):traces.append((traces[-1]<<1)^traces[-2])
    f=1
    for t in traces:f^=t
    for a in range(3,n,2):
        if n%a==0:
            g=trace_poly(a)
            q=0
            while f:
                k=f.bit_length()-g.bit_length()
                assert k>=0
                q^=1<<k;f^=g<<k
            f=q
    return f

def primes(n):
    return [i for i in range(3,n+1,2) if n%i==0 and all(i%u for u in range(3,isqrt(i)+1,2))]


def check(n):
    ps=primes(n)
    if n%2==0 or len(ps)<2 or any(n%(p*p)==0 for p in ps) or n<21:
        raise ValueError("expected odd squarefree composite n>=21")
    q=ps[-1]
    p=n//q
    collide=(q==7 and len(ps)==2)
    ids=[i for i in range(1,n//2+1) if gcd(n,i)==1]
    d=len(ids)
    def ix(i):return min(i%n,-i%n)
    f2=len({ix(pow(2,i,n)) for i in range(d)})
    F=trace_poly(n)
    assert F.bit_length()==d+1
    E=[0,2]
    for i in range(2,n//2+1):
        t=(E[-1]<<1)^E[-2]
        if t>>d:t^=F
        E.append(t)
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

    def signs(fn):return sum(int(fn(j))<<k for k,j in enumerate(ids))
    units=[]
    for f in range(3,n+1,2):
        if n%f:continue
        v=0
        for r in range(1,f,2):
            x=E[ix((n//f)*r*((n+1)//2))]
            if r>1 and gcd(r,f)==1:units.append((mul(v,inv(x)),signs(lambda j:(r*j//f-j//f)%2)))
            v^=x
    units.append((1,0))  # 2-eta_1, a unit at composite conductor
    for f in range(3,n,2):
        if n%f or f in ps:continue
        i,j=ix(((n//f)+1)*((n+1)//2)),ix(((n//f)-1)*((n+1)//2))
        units.append((mul(E[j],inv(E[i]^E[j])),signs(lambda h:ix(i*h)>ix(j*h))))
    allbits=(1<<d)-1
    # Combined digit and signature rank, with -1 included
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

    if size!=d:return 'unit rank '+str(d-size)
    rs={i:k for k,i in enumerate(ids)}
    masks={}
    def pair_sign(i,h):
        if i not in masks:
            v=[0]
            j=pow(i,-1,n)
            for a in ids:v.append(v[-1]^(1<<rs[ix(j*a)]))
            masks[i]=v
        return masks[i][h]
    @lru_cache(None)
    def ref(c,i):
        x=E[i]
        l=0 if c==0 else sq(x) if c==2 else mul(1^x^(sq(x) if c<0 else 0),inv(1^sq(x)))
        h=0 if c in [0,2] else signs(lambda j:3*ix(j*i)>n if c>0 else 6*ix(j*i)<n)
        if c==3:l,h=sq(inv(x)),signs(lambda j:4*ix(j*i)>n)
        return l,h
    group=[i for i in ids if i%p in (1,p-1)]
    # Restrict the negative signs to a prefix, up to complement.
    refmask={}
    for c in [0,1,-1,2,3]:
        allowed=[]
        for m in range(d+1):
            a,b=ref(c,1)
            b^=pair_sign(1,m)
            for i in group[1:]:
                x,y=ref(c,i)
                y^=pair_sign(i,m)
                if test(((a^x) if c==2 else 0)^((b^y)<<d)):break
            else:allowed.append(m)
        refmask[c]=allowed

    if refmask[2]:return 'initial 2'
    def run(I,c,shallow):
        a,b,k,f=I
        A,B,C,H=(E[i] if c==2 else inv(E[i]^(abs(c)==1)) for i in I)
        S=A^B^C^H
        R,T=mul(A^B,H^C),mul(A^C,H^B)
        if shallow:
            try:inv(S)
            except ValueError:return False
            J=solve(S)
            if J==None:return True
            scale=sq(inv(1^J))
            R,T=mul(R,scale),mul(T,scale)
        m,w=solve(R),solve(T)
        impossible=m==None or w==None
        du=su=0
        if abs(c)==1:
            for i in I:
                x=E[i]
                du^=mul(1^x^(sq(x) if c<0 else 0),inv(1^sq(x)))
                su^=signs(lambda j:3*ix(i*j)>n if c>0 else 6*ix(i*j)<n)
        if c==3:
            du=sq(S)
            for i in I:
                su^=signs(lambda j:4*ix(i*j)>n)
        for h0 in refmask[0 if c==2 else c]:
            s0=su
            for i in I:s0^=pair_sign(i,h0)
            if s0:return False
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
        # At n=21 or 35 allow a common parity in X and X-r.
        if collide:
            l,v=diff(3,4),neg(3,4)
            red,size=reducer([pair(x,0,v,0) for x,v in units]+[pair(0,x,0,v) for x,v in units]+[pair(l,l,v,v)])
        if size!=2*d+collide:return False
        def obs(r,t,i,j):
            x=(r^t^mul(sq(i),dr)^mul(sq(j),dt))
            y=(t^mul(sq(i),1^dr)^mul(sq(i^j),1^ds))
            return red(pair(x,y,0,0))
        torsion=[obs(0,0,k,0) for k in kernel]+[obs(0,0,0,k) for k in kernel]
        assert torsion[0]==torsion[len(kernel)]==0
        if len(kernel)>1:
            try:u0=inv(S)
            except ValueError:return False
            L=mul(A^B,u0);N=mul(A^C,u0)
            cr,ct=sq(L)^L,sq(N)^N
            extra=[obs(mul(cr,e),mul(ct,e),mul(L,e),mul(N,e)) for e in kernel]
            assert extra[0]==0
        else:extra=[]
        both=torsion+extra
        if not shallow and rank(both)!=3*(len(kernel)-1):return False
        span=both if shallow else torsion
        return impossible or rank(span+[obs(R,T,m,w)])>rank(span)

    # Up to 25 choices, each in one inertia group above q.
    opts=list(islice((I for I in combinations(group,4) if len(ps)>2 or len({min(i%q,-i%q) for i in I})==4),25))
    if collide:
        pairs0=[tuple(a for a in group if min(a%q,-a%q)==j) for j in [1,2,3]]
        opts=[a+b for a,b in combinations(pairs0,2)]
        opts.extend(a+(b,c) for a in pairs0 for b,c in combinations([x for x in group if x not in a],2) if min(b%q,-b%q)!=min(c%q,-c%q))

    if not opts:return 'few'
    result=[]
    for c in (2,0,1,-1,3):
        for h in ([False,True] if c!=0 else [False]):
            if h and c==3 and n==21:
                # Recenter at -4/3. Homogeneous F21(-4,3).
                a,b=-4,3
                assert a**6-a**5*b-6*a**4*b**2+6*a**3*b**3+8*a*a*b**4-8*a*b**5+b**6==43**2
                result.append('R' if result[-1]!='-' else '-')
            else:
                result.append(str(next((i for i,I in enumerate(opts,1) if run(I,c,h)),'-')))
    return ' '.join(result)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run without -O")
    for n in (range(21,int(argv[1])+1,2) if len(argv)==2 else map(int,argv[1:])):
        ps=primes(n)
        if len(ps)>=2 and all(n%(p*p) for p in ps):
            print(n,check(n),flush=True)
