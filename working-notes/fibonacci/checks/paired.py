"""Check the arithmetic in Part VI with the Python standard library."""
from collections import Counter
from functools import cache
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

counts = Counter()

def jac(a,n):
    assert n>0 and n%2
    s=1
    while n>1:
        a%=n
        if not a:
            return 0
        while a%2==0:
            a//=2
            if n%8 in (3,5):
                s*=-1
        if a%4==n%4==3:
            s*=-1
        a,n=n,a
    return s

def odd(x):
    return x//(x&-x)

@cache
def f(m,a):
    assert a%2 and gcd(a,m)==1
    return sum((a*i//m)+(2*a*i//m) for i in range(m//6+1,m//3+1))%2

def saw(i,m):
    return 2*(i%m)-m if i%m else 0

@cache
def Q(m,a):
    """4 m^2 Q_m(a), equal to 4 Q_m(a) modulo 16 when Q_m(a) is 2-integral."""
    assert gcd(a,m)==1
    b=a*pow(2,-1,m)
    value=sum(saw(i,m)*(saw(i*a,m)-saw(i*b,m)) for i in range(1,m))
    assert value%4==0
    return value

for u in range(1,120,2):
    for a in range(1,130,2):
        if gcd(a,3*u)>1:
            continue
        assert (8*(f(3*u,a)+(a%3==2))+Q(3*u,a)-Q(u,a)-Q(3*u,1)+Q(u,1))%16==0,(u,a)
        assert (8*(f(9*u,a)+f(3*u,a))+Q(9*u,a)-2*Q(3*u,a)+Q(u,a))%16==0,(u,a)
        counts['paired Dedekind formulas']+=1

def sequences(B,lim):
    F,V=[0,1],[2,B]
    for seq in (F,V):
        for _ in range(2,lim+1):
            seq.append(B*seq[-1]+seq[-2])
    return F,V

for B in range(1,20,2):
    F,V=sequences(B,2500)
    for m in range(3,145,6):
        for t in range(1,110):
            if t%3==0:
                continue
            h=gcd(m,t)
            u,v=m//h,t//h
            assert jac(V[2*t],odd(V[m]))==(-1)**f(u,4*v+u),(B,m,t)
            counts['twice local']+=1
            if t%2==0:
                continue
            for r in (2,4,8,16):
                assert jac(F[r*t],odd(V[r*m]))==(-1)**((r>2)+f(u,v)+f(u,2*v+u)),(B,m,t,r)
                counts['higher local']+=1

def jD(N,x):
    """Direct sawtooth sum at [x:1]."""
    h=pow(2,-1,N)
    T=sum(saw(i,N)*(saw(i*x,N)-saw(i*x*h,N)) for i in range(N) if gcd(i,N)==1)
    assert T%8==0
    return T//8%2

@cache
def jT(N,x):
    """By cotangent inclusion-exclusion with full moduli v and (x,v)=h.
    4 h J_{v/h}(x/h) = h Q(v/h,x/h)/(v/h); division here is modulo 16.
    """
    def mobius(n):
        j=1
        for p in range(2,n+1):
            if n%p==0:
                j*=-1
                n//=p
                if n%p==0:
                    return 0
            if n==1:
                break
        return j
    T=0
    for v in range(1,N+1):
        if N%v==0:
            h=gcd(x,v)
            T+=mobius(N//v)*h*Q(v//h,x//h)*pow(v//h,-1,16)
    assert T%8==0
    return T//8%2

@cache
def H(N,x):
    return (jT(N,x)+jT(N//3,x))%2

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def floors(N,n,x):
    s=0
    for d in divisors(n):
        h=gcd(x,d)
        m=N//n*d//h
        a=x//h
        if a%2==0:
            a+=m
        s+=f(m,a)+f(m//3,a)
    return s%2

for b,n in ((2,5),(2,7),(2,11),(3,5),(4,7),(2,35),(3,35),(2,77),(2,385)):
    N=3**b*n
    for x in range(1,N):
        if x%3==0 or N>1500 and x>120:
            continue
        assert H(N,x)==(jD(N,x)+jD(N//3,x))%2==floors(N,n,x),(N,x)
        counts['three-way H equality']+=1

for b,n in ((2,5),(2,7),(3,5),(2,35),(2,55),(3,35),(2,385)):
    N=3**b*n
    for B in (1,3,5):
        F,V=sequences(B,4*N)
        indices=[k*d for k in (3**b,3**(b-1)) for d in divisors(n)]
        for t in range(1,min(100,N+1)):
            if t%3==0:
                continue
            assert prod(jac(V[2*t],odd(V[m])) for m in indices)==(-1)**H(N,4*t)
            counts['twice products']+=1
            if t%2==0:
                continue
            for r in (2,4):
                assert prod(jac(F[r*t],odd(V[r*m])) for m in indices)==(-1)**(H(N,t)+H(N,2*t))
                counts['higher products']+=1
            g=gcd(t,n)
            if gcd(t//g,F[g])==1:
                assert prod(jac(F[t]//F[g],odd(F[m])) for m in indices)==(-1)**(H(N,t)+H(N,g))
                counts['odd products']+=1

for label,num in counts.items():
    print(label,num)
