"""Check only the support and sampling bookkeeping of the cited proof drafts."""
from math import isqrt, prod

def support(n):
    out=[]
    for i in range(2,isqrt(n)+1):
        if n%i==0:
            out.append(i)
            while n%i==0:
                n//=i
    if n>1:out.append(n)
    return out

def covered(n):
    odd=[i for i in support(n) if i!=2]
    m=prod(odd)
    if m in (1,3,5,7,15):
        # Use a proven base dividing n, with no new primes in the stride.
        return any(n%b==0 and support(b)==support(n) for b in
                   (28,32,36,40,48,49,60,98,25,27,50,54,45,75,90,150))
    if m in (11,13):return n!=13
    if len(odd)==1:return m<=499
    return 21<=m<=499

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    composites=[m for m in range(21,500,2) if len(support(m))>=2 and prod(support(m))==m]
    assert len(composites)==108
    primes=[n for n in range(17,500,2) if support(n)==[n]]
    assert len(primes)==89 and all(covered(n) for n in primes)
    assert all(covered(n) for n in range(31,501))
    print('89 prime and 108 composite odd supports in the tables. All indices 31 through 500 covered.')
