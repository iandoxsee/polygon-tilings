"""Independent checks supporting audit-q5.md. Python 3.10+, standard library."""
from functools import cache
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from random import Random

def factors(n):
    for i in range(2, isqrt(n)+1):
        if n%i==0:
            yield i
            while n%i==0:
                n //= i
    if n>1:
        yield n

def bit(x):
    assert x.denominator%2
    return x.numerator%2

def conductor(K):
    """Use exact rational Dedekind sums throughout, no use of the autocorrelation formula."""
    ps=tuple(factors(K))
    assert 5 in ps and len(ps)>=2 and prod(ps)==K
    phi=prod(p-1 for p in ps)
    hs=[(prod(p for p,b in zip(ps,bits) if b), (-1)**bits.count(0))
        for bits in product([0,1],repeat=len(ps))]
    weights=[(a*h,b*u) for a,b in [(1,-1),(2,4),(4,-5),(8,2)] for h,u in hs]
    @cache
    def raw(N,c,e):
        # Compute 4N²S_N(c,e) as an integer.
        A=[0]+[2*i-N for i in range(1,N)]
        return Fraction(sum(A[c*i%N]*A[e*i%N] for i in range(N)),4*N*N)
    def S(N,c,e): return raw(N,c%N,e%N)
    def T(c,e): return sum(mu*h*S(h,c,e) for h,mu in hs)
    def j(c,e): return (T(c,e)-T(c,2*e))/2
    def J(c,e): return bit(j(c,e)+j(e,c))
    def Om(c,e): return sum(w*S(N,c,e) for N,w in weights)
    def C(c): return sum(Fraction(w*gcd(c,N)**2,12*N) for N,w in weights)
    def W(A,t):
        return sum(t*i//(A*K) for i in range(A*K//4+1,A*K//2) if gcd(i,A*K)==1)
    classes={}
    nonunits=0
    for t in range(1,8*K,8):
        if gcd(t,K)!=1:
            nonunits+=1
        a=(t-1)//4
        assert C(1)==C(t)==0 and bit((C(4*a)-C(0))/2)==0
        # #upper = phi(K) at level 8K.
        assert Om(t,1)/2==W(8,t)+Fraction(phi,2)-Fraction(3*t*phi,8)
        assert Om(t,1)==Om(4*a,1)-Om(4*a,t)+C(4*a)
        for e in [1,t]:
            for h,mu in hs:
                vals=[S(h,b,e) for b in [a//2,a,2*a,4*a]]
                assert len({bit(x-y) for x,y in zip(vals,vals[1:])})==1
                assert not bit(vals[1]-vals[3])
            assert bit(Om(4*a,e)/2)==J(2*a,e)
        assert W(8,t)%2 == J(2*a,1)^J(2*a,t)
        v=j(1,t)
        assert bit(v)==bit(j(2*t,1))
        key=gcd(t,K)
        x=bit(v)^W(4,t)%2
        assert classes.setdefault(key,x)==x
    return K,nonunits

def correction(d):
    """Symbolic consistency of the supports and negative inversion in (6)."""
    ps=list(factors(d))
    p=ps[-1]
    assert p>=19 and prod(ps)==d
    count=len(ps)
    z=1<<count
    pts=tuple(product(*(range(q+1) for q in ps)))
    def A(x):
        I,B,Z=[sum(1<<j for j,(t,q) in enumerate(zip(x,ps)) if t==which(q))
               for which in (lambda q:q, lambda q:(q-1)//2,lambda q:0)]
        return 1<<(I|B) ^ 1<<(z+(Z|B))
    def inv(x):
        return tuple(q if t==0 else 0 if t==q else -pow(t,-1,q)%q for t,q in zip(x,ps))
    rows={}
    def reduce(r):
        while r:
            i=r.bit_length()-1
            if i not in rows:break
            r^=rows[i]
        return r
    for x in pts:
        r=reduce(A(x)^A(inv(x)))
        if r:rows[r.bit_length()-1]=r
    c=1^(1<<(z//2))
    for i in range(z//2):
        for j in [i,i+z]:
            assert reduce(c^(1<<j)^(1<<(j+z//2)))==0
    for x in pts:
        v=A(x)^A(x[:-1]+(1,))
        assert reduce(v^(c if x[-1] in (0,p) else 0))==0
    return len(pts)

def words(p):
    M=(1,0,0,1)
    rng=Random(p)
    def mul(A,B):
        a,b,c,d=A
        x,y,z,w=B
        return ((a*x+b*z)%p,(a*y+b*w)%p,(c*x+d*z)%p,(c*y+d*w)%p)
    for _ in range(500*p):
        M=mul(M,rng.choice([(2,-5,1,-2),(4,0,0,1),(-1,0,0,1)]))
        a,b,c,d=M
        if (a!=d or b or c) and ((a-d)**2+4*b*c)%p==0:
            V=(1,0,0,1)
            for _ in range(p):V=mul(V,M)
            assert V[0]==V[3]!=0 and V[1]==V[2]==0
            return True
    return False

def extra_indices():
    lab=[j for j in range(1,28) if gcd(j,55)==1]
    bad=[j for j in lab if ((11<4*(j%11)<33)^(j%5 in (2,3))) and (j*71//55)%2]
    assert bad==[4,6,12,23,26]
    assert all(sum(j*71//55 for j in lab if j%5 in classes)%2==0
               for classes in [(1,4),(2,3)])
    tests=0
    for v in range(1,120,2):
        Q=5*v*v
        for P in range(8,1001,4):
            if gcd(P,Q)>1 or P*P<=4*Q: continue
            x,y=0,1
            old=P*P-4*Q
            for n in range(2,13):
                x,y=y,P*y-Q*x
                a=y
                while (g:=gcd(a,old))!=1:
                    a//=g
                if n>=7:
                    assert isqrt(a)**2!=a
                    tests+=1
                if (n,P,Q)==(6,8,5):
                    assert a==49
                old*=y
    return tests

if __name__=='__main__':
    assert __debug__
    levels=[3,7,11,13,17,19,21,23,29,33,39,57]
    checks=[conductor(5*d) for d in levels]
    print('Conductor checks:',len(checks),'levels,',sum(n for n,_ in checks),
          'lifts including',sum(n for _,n in checks),'nonunits')
    print('Support checks:',sum(correction(d) for d in [19,3*19,7*19,3*7*19,3*7*11*23]))
    ps=[p for p in range(19,1000,2) if list(factors(p))==[p]]
    assert all(words(p) for p in ps)
    print('Order-p words:',len(ps))
    print('Recurrence checks at 7..12:',extra_indices())
