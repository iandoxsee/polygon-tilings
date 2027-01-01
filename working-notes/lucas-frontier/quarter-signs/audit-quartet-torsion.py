"""Tests local 2-torsion on all quartets containing label 1."""
from itertools import combinations
from functools import reduce,lru_cache
from operator import xor
from collections import Counter
from math import isqrt

def add(xs):return reduce(xor,xs,0)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x ^= b
def rank(xs):
    piv={}
    for a in xs:
        while a:
            k=a.bit_length()
            if k not in piv:piv[k]=a;break
            a^=piv[k]
    return len(piv)

def run(p):
    assert all(p%j for j in range(2,isqrt(p)+1))
    d=p//2
    I=range(1,d+1)
    def fold(i):return min(i%p,(-i)%p)
    width=(p*64).bit_length()
    base=(1<<width)-1
    # Representative in (Z/8)[X]/Phi_p with constant coefficient zero.
    def norm(a):
        return tuple((x-a[0])%8 for x in a)
    def constant(t):return norm([t]+[0]*(p-1))
    one=constant(1)
    def scale(x,n):return tuple(a*n%8 for a in x)
    def plus(x,y):return tuple((a+b)%8 for a,b in zip(x,y))
    def sub(x,y):return tuple((a-b)%8 for a,b in zip(x,y))
    @lru_cache(3072)
    def pack(x):return sum(a<<(i*width) for i,a in enumerate(x))
    def mul(x,y):
        z=pack(x)*pack(y);z+=z>>(p*width)
        return norm([(z>>(i*width))&base for i in range(p)])
    def prod(xs):return reduce(mul,xs,one)
    def act(x,n):return tuple(x[i*pow(n,-1,p)%p] for i in range(p))
    def bit(x,t=0):
        assert all(x[i]==x[-i] for i in I)
        return sum(((x[i]>>t)&1)<<(i-1) for i in I)
    def low(x):return tuple(a%2 for a in x)
    eta={i:tuple(int(fold(j)==i) for j in range(p)) for i in I}
    orbits={}
    for i in I:
        if i in orbits:continue
        j=i;J=set()
        while j not in J:J.add(j);j=fold(2*j)
        w=sum(1<<(j-1) for j in J)
        for j in J:orbits[j]=w
    masks=list(dict.fromkeys(orbits.values()))
    r=len(masks);f=d//r
    assert all(w.bit_count()==f for w in masks)
    def trace(x,t=0):return add(orbits[i+1] for i in bits(bit(x,t)))
    @lru_cache(3072)
    def inv(x):
        y=one
        for _ in range(f-1):y=low(mul(y,x));y=low(mul(y,y))
        for _ in range(2):y=mul(y,sub(constant(2),mul(x,y)))
        assert mul(x,y)==one
        return y
    @lru_cache(3072)
    def reduce_unit(x):
        # sigma²(x) / x^4 removes the residue unit, leaving an odd unit.
        y=inv(x);y=mul(y,y)
        u=mul(act(x,4),mul(y,y))
        assert low(u)==low(one)
        return u
    def digit(x):return bit(sub(x,one),1)
    def idempotent(w):
        y=reduce(plus,(eta[j+1] for j in bits(w)))
        z=mul(y,y);z=mul(z,z)
        assert mul(z,z)==z and bit(z)==w
        return z
    local=[idempotent(w) for w in masks[:-1]]
    piv={}
    @lru_cache(3072)
    def lift(x):
        v=one;sig=0
        while x:
            y,t,s=piv[x.bit_length()];x^=y;sig^=s;v=mul(v,t)
        return v,sig
    for j in I:
        if j==1: u=constant(-1);sig=(1<<d)-1
        else:
            u=mul(sub(eta[j],eta[1]),inv(sub(constant(2),eta[1])))
            sig=sum((fold(j*i)>i)<<(i-1) for i in I)
        u=reduce_unit(u)
        x=digit(u)
        while x and x.bit_length() in piv:
            y,t,s=piv[x.bit_length()];x^=y;sig^=s;u=mul(u,t)
        assert x and digit(u)==x
        piv[x.bit_length()]=x,u,sig
    assert len(piv)==d
    @lru_cache(3072)
    def check(x):
        v,sig=lift(digit(x))
        diff=sub(x,v)
        assert all(a%4==0 for a in diff)
        return sig,trace(diff,2)
    @lru_cache(3072)
    def at(x,w):
        return check(plus(one,mul(w,sub(x,one))))
    summary={}
    def family(c):
        A={i:eta[i] if c==0 else inv(sub(eta[i],constant(c))) for i in I}
        D={(i,j):reduce_unit(sub(A[i],A[j])) for i in I for j in I if i!=j}
        def evaluate(Q):
            a,b,s,t=Q
            U,V= sub(A[a],A[b]),sub(A[s],A[t])
            R=trace(mul(U,V))
            S=trace(mul(sub(A[a],A[s]),sub(A[b],A[t])))
            def key(i,j):
                x=fold(i*j)
                if not c:return -x
                return int({-1:3*x<p,1:6*x<p,-2:True,2:False}[c]),x
            pairs=[sorted(Q,key=lambda i:key(i,j))[:2] for j in I]
            cols=[]
            for subset in [(a,b),(a,s)]:
                z={i:prod([D[j,i] for j in subset if i!=j]+
                          ([D[i,j] for j in Q if j!=i] if i in subset else [])) for i in Q}
                # Pairwise square classes represented by the products with the reference label.
                y={i:mul(z[i],z[a]) for i in Q}
                def col(w):
                    u={i:at(y[i],w) for i in Q}
                    sig=sum(((u[i][0]^u[k][0]) & (1<<j)) for j,(i,k) in enumerate(pairs))
                    return sig | sum(u[i][1]<<(j*d) for j,i in enumerate(Q[1:],1))
                assert not col(one)
                cols.extend(map(col,local))
            # Every terminal trace vanishes on a quartet carried into itself by
            # the involution in the local Frobenius subgroup.
            if f%2==0 and {fold(i*pow(2,f//2,p)) for i in Q}==set(Q):
                assert R==S==0
            if p==41 and c==1 and Q==(1,2,7,11):
                print("exception: masks, traces, columns",*[hex(v) for v in (*masks,R,S,*cols)])
                assert cols==[0x9f8a8,0] and R==S==0xa839b
            deficiency=2*r-2-rank(v&((1<<d)-1) for v in cols)
            extra=2*r-2-rank(cols)
            target=(R<<d)^(S<<(2*d))^((R^S)<<(3*d))
            blocked=rank(cols+[target])>rank(cols)
            return deficiency,extra,R,S,blocked
        counts=Counter();absorbed=[];fail=[];span=[];plusspan=[]
        for triple in combinations(range(2,d+1),3):
            loss,rem,R,S,blocked=evaluate((1,*triple))
            counts[bool(loss),bool(rem),bool(R or S)]+=1
            if not loss:span.extend([R,S])
            if not rem and blocked:plusspan.extend([R,S])
            if not blocked and not rem and (R or S):
                absorbed.append(triple)
            if rem and (R or S):fail.append((triple,loss,rem))
        def count(i):
            return sum(n for key,n in counts.items() if key[i])
        summary[c]=(count(0),count(1))
        if c in (2,-2):
            assert summary[c]==summary[0]
        assert rank(span)>0
        assert bool(fail)==(p==41 and c==1)
        print(p, 'infty' if not c else c, r, sum(counts.values()), *summary[c],len(fail),len(absorbed),rank(span),rank(plusspan),flush=True)
    for c in [0,1,-1,2,-2]:family(c)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print("p c r anchored sign-loss residual nonzero-terminal-residual absorbed sign-span combined-span")
    for p in [17,31,41,43]:run(p)
