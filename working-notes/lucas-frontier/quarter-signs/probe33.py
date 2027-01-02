"""Jacobi criterion against exact recurrence and a separate orientation check."""
from math import gcd, isqrt, lcm
from functools import lru_cache
from sympy import divisors, factorint, mobius, jacobi_symbol

@lru_cache(None)
def spec(n):
    return (list(factorint(n)), [(k,int(mobius(n//k))) for k in divisors(n)])

def layer(P,Q,n):
    u=[0,1]
    for i in range(2,n+1):
        u.append(P*u[-1]-Q*u[-2])
    a,b=1,1
    primes,ds=spec(n)
    for k,mu in ds:
        if mu==1:a*=u[k]
        if mu==-1:b*=u[k]
    assert b and a%b==0
    F=a//b
    assert abs(F)*lcm(*(abs(u[n//p]) for p in primes))==abs(u[n])
    return F

def jac(a,b):
    assert b>0 and b%2==1
    a%=b
    j=1
    while a:
        e=(a&-a).bit_length()-1
        a>>=e
        if e%2 and b%8 in (3,5):j=-j
        if a%4==3 and b%4==3:j=-j
        a,b=b%a,a
    return j if b==1 else 0

def probes(n,L):
    for j in range(1,L+1):
        B=8*n*j
        N=layer(1,-B,n)
        assert N>0 and N%B==1 and jac(B,N)==1
        yield B,N

def check():
    ns=range(31,201)
    cutoffs=[1,2,4,8,16,32]
    counts=[0]*len(cutoffs)
    tot=0
    misses=0
    minimum=100000
    for n in ns:
        table=list(probes(n,32))
        hit=0
        for P in range(1,13):
            for Q in range(-32,33):
                if not Q or gcd(P,Q)!=1 or P*P in (Q,4*Q):continue
                F=layer(P,Q,n)
                g=gcd(n,F)
                T=abs(F)//g
                tot+=1
                for t,(B,N) in enumerate(table,1):
                    D=Q+B*P*P
                    J=jac(D,N)
                    if t==1:
                        assert J==jacobi_symbol(D,N)
                    assert J==jac(D*Q,T)
                    if J==-1:
                        assert isqrt(T)**2!=T
                        hit+=1
                        for i,l in enumerate(cutoffs):
                            counts[i]+=int(t<=l)
                        break
                else:misses+=1
        minimum=min(minimum,hit)
    print('Indices 31..200, 1<=P<=12, 1<=|Q|<=32, admissible:',tot)
    print('Certified by first j tests:',list(zip(cutoffs,counts)))
    print('Minimum number certified per index:',minimum,'of',tot//len(ns))
    print('Unresolved by this menu:',misses)

def manufacture(n):
    from sympy import isprime, totient, primitive_root
    d=int(totient(n))//2
    p=((4*d+4)**2//n+1)*n+1
    while not isprime(p):p+=n
    r=pow(int(primitive_root(p)),(p-1)//n,p)
    s=(2+r+pow(r,-1,p))%p
    j=(-pow(8*n*s,-1,p))%p
    for jj in (j,j+p):
        B=8*n*jj
        N=layer(1,-B,n)
        assert N%p==0
        if N%(p*p):break
    assert N%(p*p)
    for t in range(2,p):
        if jac(1-t*s,p)==-1 and jac(layer(1,t,n),p)==1:break
    else:raise AssertionError(n)
    c=8*n*(N//p)
    Q=c*((t*pow(c,-1,p))%p)
    P=1+p*Q
    F=layer(P,Q,n)
    assert P*P>4*Q and F>0 and F%c==1 and jac(F,p)==1,(n,p,P*P>4*Q,F>0,F%c==1,jac(F,p),jac(layer(1,t,n),p))
    assert gcd(n,F)==1 and jac(Q+B*P*P,N)==-1 and isqrt(F)**2!=F

if __name__=='__main__':
    check()
    for n in range(31,101):manufacture(n)
    print('70 manufactured witnesses with local scalar squares at all probe primes')
