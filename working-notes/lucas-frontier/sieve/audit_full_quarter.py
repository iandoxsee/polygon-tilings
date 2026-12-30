"""Run with Python 3.10+. Arithmetic illustrations for full-quarter.md."""
from collections import Counter
from itertools import combinations,product
from math import isqrt,prod,gcd


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def divs(P):
    return [prod(d) for d in product(*[(1,p) for p in P])]


def A(q,x):
    return int(q<4*(x%q)<3*q)


P=[1229,1997,2477,1000589]
q=P[-1]
for p in P:
    u=(p-1)//4
    assert prime(p) and 4*u+1==p and prime(u) and u%8==3
e=prod((p-1)//8 for p in P)
assert all(pow(2,e,(p-1)//4)==(p-1)//4-1 for p in P)
steps=[min(d%q,-d%q) for d in divs(P[:-1])]
assert len(set(steps))==8 and q>29**4 and q>128*12**3
print("Divisor classes",steps)
counts=[sum(A(q,x*d) for d in steps) for x in (1,3)]
assert counts==[1,2]
print("Quarter counts for 1 and 3",counts)

def count_check():
    # Test (2) on three-prime supports including the small range.
    total=Counter()
    for q in range(7,257):
        if not prime(q):continue
        h=q//2
        full=(1<<h)-1
        words=[sum(A(q,d*x)<<(x-1) for x in range(1,h+1)) for d in range(h+1)]
        for p,r in combinations([i for i in range(3,q,2) if prime(i)],2):
            W=0
            for d in (1,p,r,p*r):
                W^=words[min(d%q,-d%q)]
            assert W not in (0,full)
            l=2 if (p*r)%q in (1,q-1) else 4
            total[l]+=1
    print("Nonconstant quarter words by surviving length",total)
    q=17
    steps=divs([3,5,7,13])
    mult=Counter(min(d%q,-d%q) for d in steps)
    assert all(mult[k]%2==1 for k in range(1,9))
    assert all(sum(A(q,x*d) for d in steps)%2==0 for x in range(1,q))

def change_check():
    total=0
    for P in ([3,5,7],[3,7,11],[3,5,7,11]):
        M=prod(P[:-1])
        q=P[-1]
        m=M*q
        running=0
        G=[0]
        for i in range(1,2*m+1):
            running^=int(gcd(i,2*m)==1)
            G.append(running)
        for a in range(1,q):
            x=a*pow(2,-1,q)%q
            assert G[2*M*a]==sum(A(q,x*d) for d in divs(P[:-1]))%2
            total+=1
    print("Direct comparisons with counts of odd units",total)

def coset_check():
    # The two smaller primes both admit a kernel of order 4.
    P=[5,13,17]
    M=prod(P[:-1])
    q=P[-1]
    m=M*q
    def flip(word,y):
        if gcd(y,m)!=1:return word
        loc=min(y%q,-y%q)
        # Coset label at 13 from the fourth power. Only one coset at 5.
        return word^(1<<(13*loc+pow(y,4,13)))
    word=0
    for K in range(m):
        if K%2:word=flip(word,K)
        z=(m-K-1)//2
        alt=0
        for y in range(1,z+1):
            alt=flip(alt,-2*y)
        assert word==alt
    print("Folded prefixes checked by coset",m)

count_check()
change_check()
coset_check()

def oriented_checks():
    n=0
    for P in ([3,5],[5,13],[3,5,7],[3,7,11],[5,13,17]):
        q=P[-1]
        m=prod(P)
        A=B=0
        suffix=[0]*((m+1)//2)
        for y in range(m//2,0,-1):
            B^=(1<<(((-1)**y*y)%q)) if gcd(y,m)==1 else 0
            suffix[y-1]=B
        for k in range(8*m):
            if gcd(k,2*m)==1:
                A^=1<<(((-1)**((k-1)//2)*k)%q)
            block,t=divmod(k,2*m)
            K=min(t,2*m-1-t)
            z=(m-1-K)//2
            scale=-2*(-1)**(m//2+block+int(t>=m))
            assert A==sum(1<<(scale*y%q) for y in range(1,q) if (suffix[z]>>y)&1)
            n+=1
    print("Oriented comparisons",n)
oriented_checks()
