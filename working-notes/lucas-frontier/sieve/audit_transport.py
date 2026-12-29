"""Arithmetic audit independent of the block sweep. Python 3.10+, SymPy."""
from math import gcd
from random import Random
from sympy import primerange

L, R = 60, 120
tests = [(a,b) for a in range(1,L+1) for b in range(1,L+1)
         if L%a == L%b == 0 and gcd(a,b)==1]


def lift(t,q):
    return t%q + (1-t%q%2)*q


def floors(q,t,k):
    # Sum over i = 0,...,k of floor(t*i/q), by Euclidean subdivision.
    n, m, a, b, total = k+1, q, lift(t,q), 0, 0
    while True:
        total += n*(n-1)//2*(a//m) + n*(b//m)
        a, b = a%m, b%m
        if a*n+b < m:
            return total%2
        n,b = divmod(a*n+b,m)
        a,m = m,a


def translate(q,c,k):
    base=floors(q,c,k)
    return [k%2]+[base^floors(q,c*a*pow(b,-1,q),k) for a,b in tests]


def target(q):
    return [1]+[int(2*(b*pow(a,-1,q)%q)>q) for a,b in tests]


def move(q,Q,c,C,k):
    # Preserve k modulo R, the coarse cell, and the fine index modulo L*R.
    m = L*k//q
    u = L*c*k//q
    U = m*C + (u-m*C)%(L*R)
    low = Q*U//(L*C)+1
    K = low+(k-low)%R
    assert L*K//Q == m and L*C*K//Q == U and 2*K<Q
    return K


def transfer():
    rnd=Random(783169)
    total=0
    for _ in range(500):
        p=rnd.choice([3,5,7,13,31,113,997,7207,rnd.randrange(1,10**15)*2+1])
        c=4*rnd.choice([0,1,2,1799,1800,1801,rnd.randrange(10**18)])+2
        e=rnd.choice([-1,1])
        q=c*p+e
        if q<=R or gcd(q,L)!=1:
            continue
        C=L*R+c%R
        Q=C*(L*R+p%R)+e
        assert target(q)==target(Q)
        assert translate(q,1,q//2)==translate(Q,1,Q//2)
        k=rnd.randrange(q//2+1)
        edge=rnd.randrange(L//2)*q//L
        for y in [0,k,q//2,edge,edge+1]:
            b=move(q,Q,c,C,y)
            low=Q*(L*y//q)//L+1
            a=low+(y-low)%R
            assert translate(q,c,y)==translate(Q,C,b)
            assert translate(q,1,y)==translate(Q,1,a)
            total+=1
    print('transported pairs of prefix vectors',total)


def small():
    # Top level. A local bit depends only on r modulo 2p and vanishes at 1.
    survivors=[]
    tried=0
    for q in primerange(5,121):
        for p in primerange(3,q):
            eps=(-1)**(q//2)
            if (q+eps)%p:
                continue
            tried+=1
            m=p*q
            positions=[j for j in range(1,m//2+1) if gcd(j,m)==1]
            options=set(range(len(positions)+1))
            rows={}
            for r in range(1,2*m,2):
                if gcd(r,m)>1:
                    continue
                bit=sum(2*pow(r,-1,d)>d for d in [m,p,q])%2
                word=bit
                for i,j in enumerate(positions):
                    bit^=(r*j//m)%2
                    word|=bit<<(i+1)
                diff=rows.setdefault(r%(2*p),word)^word
                options={k for k in options if not (diff>>k)&1}
                if not options:
                    break
            if options:
                survivors.append(m)
    print('small pairs tested',tried,'surviving products',survivors)
    assert survivors==[15]


if __name__=='__main__':
    assert len(tests)==45
    for q in range(5,50,2):
        for r in range(1,2*q,2):
            for k in range(q//2+1):
                assert floors(q,r,k)==sum(r*i//q for i in range(k+1))%2
    small()
    transfer()
