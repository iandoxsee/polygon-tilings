"""Independent finite checks of the Q=5 proof. Python 3.10+, assertions enabled."""
from math import gcd, isqrt, prod
from itertools import product
from functools import cache

def primes(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            yield p
            while n%p==0:n//=p
    if n>1:yield n

def upper(n):
    return [i for i in range(n//4+1,(n+1)//2) if gcd(i,n)==1]

def check(m):
    K=5*m
    ps=tuple(primes(m))
    assert 5 not in ps and prod(ps)==m
    a,b,c=map(upper,(K,4*K,8*K))
    @cache
    def J(t):
        return sum(4*i*t//K-2*i*t//K for i in a)%2
    def pair(h,k):
        # projective extension by summing over finite entries at each pole
        d=gcd(k,K)
        assert gcd(h,d)==1
        q=K//d
        r=h*pow(k//d,-1,q)*pow(d,-1,q)%q
        return sum(J(i) for i in range(r,K,q))%2
    def w(L,x,g):
        return sum(x*i//L for i in g)%2
    vals={}
    for t in range(K):
        x=t+K*((1-t)*pow(K,-1,16)%16)
        bit=pair(x-1,2)^pair(x-1,2*x)
        assert bit==w(8*K,x,c)==w(8*K,x+8*K,c),(K,x,bit)
        t4=w(4*K,x,b)^w(K,4*x,a)
        assert vals.setdefault(gcd(x,K),t4)==t4
    def at(y,z):
        return (y+m*((z-y)*pow(m,-1,5)%5))%K
    for y in range(m):
        # auxiliary zero at 5, using affine coordinates modulo m
        x=at(y,0)
        assert pair(x-1,2)==J(at((y-1)*pow(2,-1,m),2))
        d=gcd(y,m)
        assert pair(x-1,2*x)==J(at((x-1)*pow(2*x//(5*d),-1,m//d)*pow(5*d,-1,m//d)%(m//d)*(5*d),0))
    # Check the support patterns and extension by summation on a basis.
    def mask(t,a):
        return sum((r==a(p))<<i for i,(r,p) in enumerate(zip(t,ps)))
    pts=list(product(*(range(p+1) for p in ps)))
    val={}
    for t in sorted(pts,key=lambda t:sum(a==p for a,p in zip(t,ps))):
        I=mask(t,lambda p:p)
        Z=mask(t,lambda p:0)
        B=mask(t,lambda p:(p-1)//2)
        v=(1<<(I|B))^(1<<((1<<len(ps))+(Z|B)))
        val[t]=v
        if I:
            i=(I&-I).bit_length()-1
            r=0
            for a0 in range(ps[i]):r^=val[t[:i]+(a0,)+t[i+1:]]
            assert v==r
    return K

def small():
    supports=[3,7,11,13,17]
    levels=[prod(p for p,b in zip(supports,bits) if b) for bits in product(range(2),repeat=5)]
    examples=[]
    for m in sorted([9]+[m for m in levels if m>3]):
        js=upper(m)
        def word(x):return sum(i*x*k//m for i in js for k in (1,2,5,10))%2
        reps={}
        for x in range(1,m):
            g=gcd(x,m)
            if reps.setdefault(g,word(x))!=word(x):
                u=x//g
                while not (u%2 and gcd(u,m)==1):u+=m//g
                assert word(g*u)!=word(g)
                examples.append((m,g,u))
                break
        else:raise AssertionError(m)
    return examples

def check_table():
    from pathlib import Path
    actual=[]
    for row in Path(__file__).with_name("q5.md").read_text().splitlines():
        if not row.startswith("| ") or not row[2].isdigit():continue
        _,levels,u,_=row.split("|")
        for k in map(int,levels.split(",")):
            x=3 if "x=3" in u else 1
            v=u.split()[0].strip("$")
            actual.append((k,x,k+int(v[2:]) if v.startswith("k+") else int(v)))
    expected=small()
    assert sorted(actual)==expected
    return len(expected)

def check_signs():
    # Direct real sign pairings at the full level. Compare to the folded floors.
    count=0
    for m in (7,9,21,49,77):
        for B in (1,4,8,16,32,64):
            M=B*m
            L=5*M
            units=[i for i in range(1,(L+1)//2) if gcd(i,L)==1]
            for r in (2,3,5,11):
                if gcd(r,m)>1:continue
                u=1+10*B*((r-1)*pow(10*B,-1,m)%m)
                for v in (1,3,7,11,13):
                    if v%m==0:continue
                    A=min(8,B)
                    N=A*m
                    # W_8 differs by a constant from Q_8 translated by 1+2m.
                    h=(1+2*m if B>8 else 1)
                    x=v*h
                    if x%5==0:x+=2*N
                    def sign(i):return ((i*x*u//L)^(i*x//L))&1
                    assert sum(sign(i) for i in units if i%5 in (2,3))%2==0
                    assert sum(map(sign,units))%2==0
                    def Q(t,i):return t<4*(i%t)<3*t
                    def turn(t,i):
                        if t==M:return Q(t,i)
                        return turn(2*t,i)^turn(2*t,i*(1+t//2))
                    actual=sum(sign(i)*turn(N,i) for i in units)%2
                    # pairing with Q_N(h*i) replaces x by x/h before folding
                    a=x*pow(5*h,-1,2*N)%(2*N)
                    expected=sum((5*a*u*j//(5*N))^(5*a*j//(5*N)) for j in upper(5*N))%2
                    assert actual==expected,(m,B,x,u,actual,expected)
                    count+=1
    return count

def recurrences():
    count=0
    for v in (1,3,7):
        Q=5*v*v
        for P in range(4,101,4):
            if gcd(P,Q)>1 or P*P<=4*Q:continue
            U=[0,1]
            for n in range(2,181):
                U.append(P*U[-1]-Q*U[-2])
                if n<13:continue
                old=P*P-4*Q
                for p in primes(n):old*=U[n//p]
                a=U[n]
                while (g:=gcd(a,old))>1:a//=g
                assert isqrt(a)**2!=a,(P,Q,n)
                count+=1
    return count

if __name__=='__main__':
    assert __debug__
    print('Small witnesses in the proof checked:',check_table())
    print('Full sign comparisons:',check_signs())
    ms=[m for m in range(3,175,2) if m%5 and prod(primes(m))==m]+[231,273,399]
    print('Levels checked:',len(ms),'affine inputs:',sum(map(check,ms)))
    print('Recurrence checks:',recurrences())
