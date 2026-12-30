"""Finite identities. No reciprocity assumption is made."""
from math import gcd,lcm
from sympy import isprime

def rep(x,n):
    return min(x%n,-x%n)
def N(n,X,u):
    result=0
    for y in range(1,X+1,2):
        if gcd(y,n)>1:continue
        z=rep(y*u,n)
        result+=(z if z%2 else n-z)<y
    return result

def audit():
    cnt=0
    for M,q in [(15,29),(21,43),(33,67),(35,71)]:
        m=M*q
        seen={}
        for u in range(2,32):
            if gcd(u,m)>1 or u%M in (1,M-1) or u%q in (1,q-1):continue
            key=gcd(u-1,m),gcd(u+1,m)
            if key==(1,1):continue
            if key not in seen:
                seen[key]=u
                continue
            w=seen[key]
            def sig(x,n):
                return sum(rep(a*x,n)<rep(x,n) for a in (u,w))
            assert sum(sig(x,m) for x in range(1,(m+1)//2) if gcd(x,m)==1)%2==0
            for K in range(0,m//2,17):
                val=sum(sig(x,m)+sig(x,M) for x in range(1,K+1) if gcd(x,m)==1)
                X=m-2*K-2
                Y=M-2*(K//q)-2
                Z=M-2*min(K%M,M-1-K%M)-2
                assert (val+sum(N(n,l,u)+N(n,l,w) for n,l in [(m,X),(M,Y),(M,Z)]))%2==0
                cnt+=1
    checks=0
    for R in [2,3,4]:
        L=lcm(*range(1,2*R+1))
        for d in range(2,10):
            base=4*d*L**2
            p=base+1
            while not isprime(p):p+=base
            for r in range(1,d):
                Z=r*(p-1)//d-1
                for a in range(1,R+1):
                    for b in range(1,R+1):
                        if a==b:continue
                        t=a*pow(b,-1,p)%p
                        if not t%2:t+=p
                        def floor_sum(n,m,a,b):
                            acc=0
                            while True:
                                acc+=a//m*(n-1)*n//2+b//m*n
                                a,b=a%m,b%m
                                c=a*n+b
                                if c<m:return acc
                                n,m,a,b=c//m,a,m,c%m
                        for s in [(t+1)//2,(t-1)//2]:
                            assert floor_sum((Z+1)//2,p,2*s,s)%2==0
                        if Z<25000:
                            assert N(p,Z,t)%2==0
                        checks+=1
    print('Matched nonunit comparisons and barrier ratios:',cnt,checks)
if __name__=='__main__':audit()
