"""Small exact checks for sign-fibers.md. No external packages."""
from math import gcd
from itertools import combinations


def check(M,q):
    m=M*q
    U=[d for d in range(M) if gcd(d,M)==1]
    def indices(j):
        return (j*pow(M,-1,q))%q,(j*pow(q,-1,M))%M

    # Add the two representatives at each step. The endpoint mask
    # changes only on their two neighbors.
    jumps=0
    points=0
    for k in range(m//2+1):
        if gcd(k,M)==1:
            x,d=indices(k)
            for j in (x,-x):
                points^=1<<(j%q)
                jumps^=(1<<(j%q))^(1<<((j-1)%q))
        if k%43==0 or k in (1,m//2):
            predicted=0
            for d in U:
                a=((k-q*d)//M)%q
                b=((-k-1-q*d)//M)%q
                predicted^=(1<<a)^(1<<b)
            assert predicted==jumps
        if q>M:
            assert (not points)==(k in (0,m//2)), (M,q,k)
        if q>=8*M-1:
            assert points!=(1<<q)-2
    return m//2+1


if __name__=="__main__":
    assert __debug__
    primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
    n=0
    inputs=0
    for size in (1,2,3):
        for ps in combinations(primes,size):
            M=1
            for p in ps:M*=p
            for q in primes:
                if q>max(ps) and M*q<10000:
                    n+=check(M,q)
                    inputs+=1
    print(inputs,"radicals,",n,"prefixes")
