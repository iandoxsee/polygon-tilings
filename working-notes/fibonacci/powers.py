"""Replay powers.md with integer arithmetic, Python 3.10+."""
from math import gcd, isqrt
from itertools import combinations
assert __debug__

def primes(n):
    return [p for p in range(5,n+1,2) if all(p%i for i in range(2,isqrt(p)+1))]

def J(n,u):
    return sum(j*u//n for j in range(n//6+1,n//2+1) if gcd(j,n)==1)%2

def D(p):
    a = p-(1 if p%3==1 else -1)
    return a&-a

def odd_rep(x,n):
    x%=n
    return x+n if x%2==0 else x

count = 0
for p in primes(10000):
    v=p+D(p)
    assert J(p,v)==1 and J(p,3*v)==0
    count+=1
print(count,"prime tripling witnesses")

count = 0
for p in primes(500):
    for M in [p*p,p**3,p**4]:
        if M>400000:
            continue
        u=M+((p*p-1)&(1-p*p))
        assert J(M,u)^J(M//p,u)
        count+=1
print(count,"nonzero top differences at prime powers")

count = 0
for p in primes(100):
    for M in [9*p*p,27*p*p,9*p**3,81*p**3]:
        if M>125000:
            continue
        for k in range(1,p):
            v=odd_rep(-pow(3*k,-1,p),p)
            assert J(M,1+2*k*(M//p)) == (J(p,v)^J(p,3*v))
            count+=1
print(count,"mixed identities at multiples of nine")

# For small supports, recover actual multipliers violating the predicted
# symmetry even after adjoining the outside primes.
count=0
for p in primes(19):
    for b in [0,2]:
        M=3**b*p*p
        t=1+2*(M//p)
        pool=[r for r in primes(19) if r!=p and pow(r,p-1,p*p)!=1]
        for j in range(3):
            for sub in combinations(pool,j):
                s=1
                for r in sub: s*=r
                if M*s>45000:
                    continue
                m=M*s
                def value(u):
                    z=u%M
                    while gcd(z,m)!=1 or z%2==0: z+=M
                    return J(m,s*z)
                assert any(value(t*x)!=value(x) for x in range(1,M,2) if gcd(x,M)==1)
                count+=1
print(count,"projected differences after adjoining outside primes")
assert pow(83,4870,4871**2)==pow(4871,82,83**2)==1
assert pow(83,4870,4871**3)!=1 and pow(4871,82,83**3)!=1
print("The two tests at 83 and 4871 both fail at exponent 2 and work at 3.")
