"""Direct parity checks below the determinant bound in sparse-quarter.md."""
from math import isqrt
from collections import Counter

def sieve(n):
    a=bytearray([1])*(n+1)
    a[0]=a[1]=0
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return [p for p,b in enumerate(a) if b]

def factors(n,primes):
    for p in primes:
        if p*p>n:
            break
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
    if n>1:
        yield n

def check(q,d,P):
    # Generate the subgroup of order 2^e and one subgroup of each odd
    # prime order in the folded group of size h.
    h=q//2
    g=2
    while any(pow(g,(q-1)//p,q)==1 for p in [2]+P):
        g+=1
    assert g<q
    a=[pow(g,i*d,q) for i in range(h//d)]
    for p in P:
        a+=[y*pow(g,h//p,q)%q for y in a]
    assert len({min(x,q-x) for x in a})==len(a)
    # One odd parity is an exact certificate. Check all x if needed.
    for x in range(1,h+1):
        if sum(q<4*(y*x%q)<3*q for y in a)%2:
            return x
    raise AssertionError((q,d,P,a))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    primes=sieve(26**4)
    count=Counter()
    largest=0
    for q in primes:
        if q<7:
            continue
        h=d=q//2
        while d%2==0:
            d//=2
        if d==1:
            continue
        P=list(factors(d,primes))
        r=(h//d)*(1<<len(P))
        if r>8 or q>(4*r-6)**(r//2):
            continue
        largest=max(largest,check(q,d,P))
        count[r]+=1
    print('Checks by support',dict(count),'maximum x',largest)
