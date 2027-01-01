"""Audit the primitive-part reduction, including all four Lean examples."""
from math import gcd,isqrt,prod

def primes_of(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            yield p
            while n%p==0:n//=p
    if n>1:yield n

def check(P,Q,limit):
    t=[0,1]
    all_old=abs(P*P-4*Q)
    count=0
    for n in range(2,limit+1):
        t.append(P*t[-1]-Q*t[-2])
        N=abs(t[n])
        if not N:break
        count+=1
        w=abs(P*P-4*Q)*prod(abs(t[n//p]) for p in primes_of(n))
        r=N
        k=0
        while (g:=gcd(r,w))>1:
            r//=g
            k+=1
        # Second method compares against every earlier term. The exponent
        # exceeds every possible multiplicity in N.
        assert r==N//gcd(N,pow(all_old,N.bit_length(),N))
        if N<10**7:
            direct=False
            for prime in primes_of(N):
                if all_old%prime==0:continue
                a=N
                parity=0
                while a%prime==0:
                    parity^=1
                    a//=prime
                direct|=bool(parity)
            assert direct==(isqrt(r)**2!=r)
        all_old*=N
        if (P,Q)==(1,2) and n in (30,31,36,60):
            assert (k,r)=={30:(2,1),31:(0,7193),36:(2,37),60:(1,59)}[n]
            print('n, U_n, weight, iterations, residual:',n,t[n],w,k,r)
    return count

if __name__=='__main__':
    assert __debug__
    print('Individual checks:',sum(check(P,Q,80) for P in range(-10,11)
          for Q in range(-10,11) if P and Q))
