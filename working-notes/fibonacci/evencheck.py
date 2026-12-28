"""Direct first-appearance checks by exact gcd stripping and square tests."""
from math import gcd,isqrt
assert __debug__

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def check(P,C,N):
    seq=[0,1]
    for _ in range(N-1):
        seq.append(P*seq[-1]+C*seq[-2])
    ps=primes(N)
    misses=[]
    for n in range(3,N+1):
        z=seq[n]
        for term in [P*P+4*C]+[seq[n//p] for p in ps if n%p==0]:
            while (g:=gcd(z,term))>1:
                z//=g
        if isqrt(z)**2==z:
            misses.append(n)
    print((P,C),'through',N,'failures',misses)
    return misses

def periods():
    for P,C,m,d in [(1,4,3,8),(1,4,7,16),(6,1,19,8),(6,1,7,16)]:
        a,b=(0,1) if P==1 else (2,6)
        seq=[a]
        for i in range(d):
            a,b=b%m,(P*b+C*a)%m
            seq.append(a)
        if P==1:
            assert (a,b)==(0,1 if m==3 else 2)
        else:
            assert (a,b)==(2,6)
        print('P',P,'mod',m,'odd positions',seq[1:d:2])

periods()
assert check(1,4,4096)==[4,8,18]
assert check(6,1,4096)==[]

def coefficients():
    from fractions import Fraction
    from math import comb,factorial
    examples=0
    for p in primes(200):
        if p==2:
            continue
        m=(p-1)//2
        k=m//2
        for q in [-1,1]:
            f=[(-q)**i * (p*comb(p-i,i)//(p-i)) for i in range(m+1)]
            c=[Fraction(1)]
            for j in range(1,k+1):
                c.append(Fraction(f[j]-sum(c[i]*c[j-i] for i in range(1,j)),2))
                v=factorial(j)
                assert c[-1].denominator==2**j*(v & -v)
            t=6**p+2
            a,b=2,t
            for _ in range(1,p):
                a,b=b,t*b-q*a
            z=b//t
            assert z==sum(f[i]*t**(2*m-2*i) for i in range(m+1))
            u=sum(c[i]*t**(m-2*i) for i in range(k+1))
            err=Fraction(1,4**k)
            assert (u-err)**2<z<(u+err)**2
            assert (u.denominator==1)==(p in [3,7])
            assert isqrt(z)**2<z
            examples+=1
    print(examples,'trace-square approximation checks')

coefficients()
