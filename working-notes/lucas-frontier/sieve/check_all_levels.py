"""Projection and nullity checks for all-levels.md. Exact binary arithmetic."""
from math import gcd, isqrt, lcm, prod
from functools import cache
from itertools import product

def primes(n):
    for i in range(3, isqrt(n)+1, 2):
        if n%i==0:
            yield i
            while n%i==0:
                n//=i
    if n>1: yield n

@cache
def G(n):
    return [i for i in range(1,n//2+1) if gcd(i,n)==1]

def E(n,x,u,j):
    return (x*u*j//n-x*j//n)%2

def R(m,x,u,y,v):
    return sum(E(m,x,u,j)*E(m,y,v,j) for j in G(m))%2

def lifted(m,x,u,y,v):
    g,h=gcd(m,x),gcd(m,y)
    a,b=m//g,m//h
    d=gcd(a,b)
    if d==1 or any((a*b)%p for p in primes(m)):return 0
    def shifts(c):
        S=[1]
        for p in primes(c):
            if d%p:
                S+=[z*pow(p,-1,d) for z in S]
        return S
    return sum(R(d,x//g*s,u,y//h*t,v) for s,t in product(shifts(a),shifts(b)))%2

def rank(rows):
    basis={}
    for a in rows:
        while a and a.bit_length() in basis:a^=basis[a.bit_length()]
        if a:basis[a.bit_length()]=a
    return len(basis)

def order(t,m):
    k=1
    while pow(t,k,m) not in [1,m-1]:k+=1
    return k

@cache
def signs(m,x,u):
    return sum(E(m,x,u,j)<<i for i,j in enumerate(G(m)))

def test(m,S):
    n=len(G(m))
    step=prod(S)
    assert gcd(m,step)==1
    B=rank(signs(m,x,u) for x in range(1,m) for u in range(1,2*m,2) if gcd(u,m)==1)
    shifts=[1,2]
    for p in S:shifts+=[p*i for i in shifts]
    J=[j for j in G(m) if 4*j>m]
    if any(sum(E(m,x*s,u,j) for j in J for s in shifts)%2
           for x in range(1,m) for u in range(1,2*m,2) if gcd(u,m)==1):return 0
    def D(x):
        y=0
        # delta_2^2=delta_4 in characteristic 2
        for z in shifts[::2]:
            for t in [1,4]:
                r=x*z*t%m
                y^=1<<G(m).index(min(r,m-r))
        return y
    r=rank(D(x) for x in G(m))
    assert 2*B+r<=2*n
    return 1

if __name__=='__main__':
    count=0
    for m in (15,21,45,63,75,105,135,165,175,225,315):
        for x,y in product(range(1,m,2),repeat=2):
            for u,v in ((11,13),(17,19),(23,29)):
                if gcd(m,u*v)==1:
                    assert R(m,x,u,y,v)==lifted(m,x,u,y,v),(m,x,u,y,v)
                    count+=1
    print("Direct inner product checks",count)
    total=0
    for m in range(5,91,2):
        for S in [(),(3,),(5,),(7,),(11,),(3,5),(3,7),(5,7),(3,5,7),(3,5,7,11)]:
            if gcd(prod(S),m)==1:
                total+=test(m,S)
    print("Exact nullity bounds at vanishing tests",total)
