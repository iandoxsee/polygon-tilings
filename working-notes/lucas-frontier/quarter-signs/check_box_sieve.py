"""Check the coefficient sieve against homogeneous cyclotomic factors."""
from math import gcd, isqrt, prod
from check_transfer import terms, primes


def divisors(n):
    return [i for i in range(1,n+1) if n%i == 0]


def mobius(n):
    return 0 if prod(primes(n)) != n else (-1)**len(primes(n))


def homogeneous(P,Q,n):
    a=terms(P,Q,n)
    v=1
    for d in divisors(n):
        if mobius(n//d)==1:
            v*=a[d]
    for d in divisors(n):
        if mobius(n//d)==-1:
            assert v%a[d]==0
            v//=a[d]
    return v


def primitive(P,Q,n):
    # Direct removal of all preceding terms, no order lemma.
    a=terms(P,Q,n)
    v=abs(a[n])
    assert v
    for x in [P*P-4*Q]+a[1:n]:
        while (g:=gcd(x,v))>1:
            v//=g
    return v


def exact():
    total=miss=0
    for P in range(1,12):
        for Q in range(-9,10):
            if not Q or gcd(P,Q)!=1 or (Q==1 and P<=2):
                continue
            for n in range(3,81):
                f=abs(homogeneous(P,Q,n))
                v=primitive(P,Q,n)
                assert f%v==0
                u=f//v
                for r in primes(n):
                    while u%r==0:
                        u//=r
                assert u==1
                if isqrt(v)**2==v:
                    miss+=1
                    for r in primes(n):
                        while f%r==0:
                            f//=r
                    assert isqrt(f)**2==f
                total+=1
    print('Index part checked by direct removal',total,'including misses',miss)


def poly(R,ell):
    # Polynomial quotient rather than the product formula at singular points.
    polys={}
    for d in divisors(R):
        a=[-1]+[0]*(d-1)+[1]
        for k,b in polys.items():
            if d%k:
                continue
            q=[0]*(len(a)+1-len(b))
            for i in reversed(range(len(q))):
                q[i]=a[i+len(b)-1]%ell
                for j,c in enumerate(b):
                    a[i+j]-=q[i]*c
            assert all(t%ell==0 for t in a)
            a=q
        polys[d]=a
    return polys[R]


def local():
    count=fibres=0
    for ell in (31,43,61,101,127,181,251,503,1009):
        sq={x*x%ell for x in range(1,ell)}
        for R in (2,3,5,6,7,10,15,21,30,35):
            f=poly(R,ell)
            phi=len(f)-1
            for w in (1,R,R**2,R**50):
                if R*w<=2:
                    continue
                for Q in (1, next(i for i in range(2,ell) if i not in sq)):
                    a=(Q in sq)
                    g=gcd(2*w,ell-1)
                    def F(z):
                        v=0
                        for c in reversed(f):
                            v=(c+v*z)%ell
                        return v
                    S=[F(pow(t,w,ell)) for t in range(1,ell) if (t in sq)==a]
                    b=sum(1 if v in sq else -1 if v else 0 for v in S)
                    assert (2*b)**2 <= (phi*g-1)**2*ell
                    assert 2*S.count(0)<=phi*g
                    count+=1
                    # Both coefficient directions, excluding t = +/-1.
                    for t in range(2,min(ell-1,20)):
                        if (t in sq)!=a or R*w>100:
                            continue
                        P=next(k for k in range(1,ell) if k*k*t%ell==Q*(1+t)**2%ell)
                        # alpha/beta=t, beta=P/(1+t).
                        # Lift P by ell to avoid zero Lucas terms in integer division.
                        beta=P*pow(1+t,-1,ell)%ell
                        assert homogeneous(P+ell,Q,R*w)%ell==pow(beta,w*phi,ell)*F(pow(t,w,ell))%ell
                        Q1=t*pow((1+t)**2,-1,ell)%ell
                        assert homogeneous(1+ell,Q1,R*w)%ell==pow(1+t,-w*phi,ell)*F(pow(t,w,ell))%ell
                        fibres+=2
    print('Finite-field character and zero bounds',count,'coefficient identities',fibres)


def linear():
    # For V=P^2-2Q, trace_j = alpha^(2j)+beta^(2j). Reciprocity
    # pairs the powers around the central coefficient of Phi_n.
    modulus=1000003
    cases=0
    for n in range(31,101):
        f=poly(n,modulus)
        h=len(f)//2
        assert len(f)==2*h+1 and f==f[::-1]
        for a,b,c,d in [(4,4,1,0),(0,7,2,-3),(3,1,0,2),(5,-2,-1,8),(-2,3,3,1)]:
            assert a*d!=b*c
            for x in range(-7,8):
                P,Q=a*x+b,c*x+d
                if not P*Q or gcd(P,Q)!=1 or (Q==1 and abs(P)<=2):
                    continue
                V=P*P-2*Q
                trace=[2,V]
                for _ in range(2,h+1):
                    trace.append(V*trace[-1]-Q*Q*trace[-2])
                value=f[h]*Q**h+sum(f[h+j]*Q**(h-j)*trace[j] for j in range(1,h+1))
                assert (value-homogeneous(P,Q,n))%modulus==0
                cases+=1
    print('Trace polynomials on linear families',cases)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    exact()
    local()
    linear()
