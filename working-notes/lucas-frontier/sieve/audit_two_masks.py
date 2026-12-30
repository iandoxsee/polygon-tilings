"""Direct folded-residue checks for two-masks.md. Python 3.10+."""
from math import isqrt


def block(n):
    return n & -n


def audit(p):
    d=p//2
    tables={}

    def test(l,r,x,D):
        # Sum on (l,r]. Also check its complement.
        u=x*pow(D,-1,p)%p
        if u not in tables:
            bits=[0]
            for j in range(1,d+1):
                v=u*j%p
                w=3*v%p
                bits.append(bits[-1]^((min(v,p-v)+min(w,p-w))%2))
            assert bits[d]==0
            tables[u]=bits
        assert tables[u][r]!=tables[u][l],(p,l,r,x,D)

    for t in range(1,d):
        D=block(t+t%2) if 3*t<p else 2*block(d-t)
        test(0,t,1,D)
    n=p//3
    for t in range(n+1,4*p//9+1):
        if (t-n)%2:test(n,t,1,1)
        else:test(n,t,3,block(t-n))
    for r in range(1,n+1):
        for l in (range(r) if p<=499 else [0,r-1,r//2]):
            a=r-l if (r-l)%2==0 else r+l+1
            test(l,r,1,block(a))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    count=0
    for p in range(5,5000,2):
        if all(p%j for j in range(3,isqrt(p)+1,2)):
            audit(p)
            count+=1
    print('Primes checked:',count)
    print('All proper prefix and suffix cuts and extended upper cuts through 4999.')
    print('All lower-third intervals through 499 and selected longer runs through 4999.')
