"""Exact arithmetic checks for prime-sieve.md. Python 3.10+, standard library."""
from math import gcd, isqrt, prod
from collections import Counter
from functools import cache

def primes(n):
    return [i for i in range(2,n+1) if all(i%j for j in range(2,isqrt(i)+1))]

def jac(a,n):
    assert n%2 and n>0
    r=1
    a%=n
    while a:
        while not a%2:
            a//=2
            if n%8 in (3,5):r=-r
        if a%4==n%4==3:r=-r
        a,n=n%a,a
    assert n==1
    return int(r<0)

@cache
def divisors(n):
    return [d for d in range(1,n) if n%d==0]

@cache
def hom(P,Q,n):
    u,v=0,1
    for _ in range(n):
        u,v=v,P*v-Q*u
    return u//prod(hom(P,Q,d) for d in divisors(n) if d>1)

def parameters(P,Q,a):
    if not a:
        return P*P-2*Q,-Q
    V=P
    for _ in range(a):
        V,Q=V*V-2*Q,Q**2
    return V,isqrt(Q)

def endpoints(b,v,H):
    # cos(2 pi eta) = -b/(2v). Count sign changes of sin(2 pi h eta).
    # The phase advances by less than pi per step and no value is zero.
    assert abs(b)<2*abs(v)
    s=-b if v>0 else b
    u,w,z=0,1,0
    cut=[0,0]
    for h in range(2,H+1):
        u,w=w,s*w-v*v*u
        assert w
        z+=int(u*w<0)
        cut.append(z//2)
    return cut

def reference(P,Q,v):
    # Reference sign as a tuple of prefix denominators (empty means positive).
    if P%2 and Q%2:
        return (6,2) if v%4==1 else (3,)
    if Q%2 and v%4==3:
        return (2,)
    return ()

def test_unit(r,b,v,n):
    x=-b*pow(v,-1,n)%n
    u,w,total=2,x,1
    for _ in range((r-1)//2):
        total=(total+w)%n
        u,w=w,(x*w-u)%n
    return jac(total,n)

def run():
    counts=Counter()
    refs=Counter()
    cases=[(1,2),(3,4),(1,3),(1,5),(2,3),(4,5),(5,7),(5,8)]
    for P,Q in cases:
        for a in range(4):
            b,v=parameters(P,Q,a)
            cuts=endpoints(b,v,3000)
            ref=reference(P,Q,v)
            rho=int(v%4==2 and Q%2==0)
            def L(h):
                return [cuts[h]]+[h//z for z in ref+((2,) if v>0 else ())]
            for D in ([1,3,5,9,15,25,45] if a<2 else [1,3,5]):
                T=[D//e for e in divisors(D)+[D] if all(e%(q*q) for q in (3,5))]
                for p in primes(61):
                    if p<=max(3,D):
                        continue
                    m=D*p
                    n=abs(hom(P,Q,m<<a))
                    assert n%2
                    refnorm=hom(3,2,m)
                    for r in [13,37,61,73,97]:
                        if r==p:continue
                        # Verify the strengthened law (1) including the actual symbol at B.
                        J=jac(2**r-1,refnorm)
                        S=sum(r*j//m for d in L(m) for j in range(1,d+1) if gcd(j,m)==1)%2
                        B=test_unit(r,b,v,n)
                        assert S==(rho*J+B)%2,(P,Q,m,r)
                        refs[(ref,rho)]+=1
                        counts["Hilbert identity"]+=1
                        assert J==(jac(refnorm,2**r-1)+int(refnorm%4==3))%2
                        def F(h):
                            return sum(h*k//r for d in L(r) for k in range(1,d+1))%2
                        rev=sum(sum(c*z for c,z in zip(L(h),L(r)))+F(h)
                                 for t in T for h in (t,t*p))%2
                        assert rev==S
                        counts["floor inversion"]+=1
                        if D==1:
                            y=(-p)%(2*r)
                            flipped=jac(2**r-1,2**y-1)
                            assert J!=flipped
                            assert (F(p)+F(y)+rho*(J+flipped))%2==(cuts[r]+rho)%2
                            counts["opposite classes"]+=1
                        if isqrt(n)**2==n:
                            assert S==rho*J
                            counts["square norm tests"]+=1
    print(dict(counts))
    print("Reference sign and dyadic case counts",sorted(refs.items()))

def progression_check():
    """Check Section 4 by comparing directly evaluated bits on the same progression."""
    samples=matches=flips=0
    tests=[r for r in primes(5000) if r%12==1 and r>100]
    for P,Q in ((1,2),(1,3),(1,5),(2,3),(3,4)):
        b,v=parameters(P,Q,0)
        cuts=endpoints(b,v,5000)
        ref=reference(P,Q,v)
        rho=int(v%4==2 and Q%2==0)
        def L(h):
            return [cuts[h]]+[h//z for z in ref+((2,) if v>0 else ())]
        for D,T in ((3,[1,3]),(5,[1,5]),(9,[3,9]),(15,[1,3,5,15])):
            def count(c):
                return sum(cuts[t*c] for t in T)%2
            c=next(c for c in range(13,100,12) if count(c)!=count(1))
            previous={}
            for r in tests:
                def F(h):
                    return sum(h*k//r for d in L(r) for k in range(1,d+1))%2
                def at(x):
                    # The common reciprocity sign in (4) cancels in the difference.
                    sym=jac(hom(2**x+1,2**x,D)*hom(3,2,D),2**r-1)
                    return (sum(F(t*x) for t in T)+rho*sym)%2
                bit=at(c)^at(1)
                rem=r%(12*D*c)
                samples+=1
                if rem in previous:
                    old,cut=previous[rem]
                    assert bit^old==(cuts[r]^cut)%2
                    matches+=1
                    flips+=int(old!=bit)
                previous[rem]=bit,cuts[r]
    print("Progression tests",samples,"repeat comparisons",matches,"opposite parity",flips)

if __name__=="__main__":
    run()
    progression_check()
