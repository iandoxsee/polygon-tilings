"""Finite checks of local-words.md. Standard library, assertions enabled."""
from itertools import product
from math import gcd, isqrt
from check_transfer import terms, witness
from check_box_sieve import homogeneous
from check_common_order import prime_list


def prime(l):
    return l>1 and all(l%j for j in range(2,isqrt(l)+1))


def bit(x,l):
    assert x%l
    return int(pow(x,(l-1)//2,l)!=1)


def labels(m):
    return [a for a in range(1,m//2+1) if gcd(a,m)==1]


def label(a,m):
    return min(a%m,-a%m)


def word(l,g,m):
    assert prime(l) and l%(4*m)==1
    assert pow(g,m,l)==1 and all(pow(g,j,l)!=1 for j in range(1,m))
    w=[bit(pow(g,a,l)-1,l) for a in labels(m)]
    return [x^w[0] for x in w]


def shift(v,q,m):
    return {label(x*q,m) for x in v}


def closure(m):
    # Work on the entire quotient for the small test conductors.
    G=labels(m)
    todo=[{1}]
    seen=set()
    while todo:
        v=todo.pop()
        key=tuple(sorted(v))
        if key in seen:
            continue
        assert v
        seen.add(key)
        for q in G[1:]:
            u=shift(v,q,m)
            todo.extend([u,v^u])
    return seen


def signal(n,m):
    v={1}
    for p in prime_list(n):
        if n%p:
            continue
        v ^= shift(v,p,m)
        t=n//p
        while t%p==0:
            v=shift(v,p,m)
            t//=p
    return v


def case(P,Q,data,extra):
    W=[]
    for l,g in data:
        assert (P*P*g-Q*(1+g)**2)%l==0 and Q%l
        w=word(l,g,9)
        W.append(w)
        print(P,Q,'tester',l,'root ratio',g,'bits',w)
    assert {tuple(w) for w in W} in ({(0,1,1),(0,0,1)},{(0,1,0),(0,0,1)})
    for v in closure(9):
        if len(v)%2==0:
            assert any(sum(w[labels(9).index(a)] for a in v)%2 for w in W)
    # Check the power of two from 32 onward by its entire state cycle.
    a,b=P%extra,Q%extra
    for _ in range(4):
        a,b=(a*a-2*b)%extra,b*b%extra
    states=set()
    while (a,b) not in states:
        states.add((a,b))
        assert bit(2*a,extra)==1
        a,b=(a*a-2*b)%extra,b*b%extra
    print('dyadic check modulo',extra,sorted(states))
    p=1033
    assert prime(p) and p%9==7 and (P*Q*(P*P-4*Q))%p
    u=terms(P,Q,8)
    print('U at 1,2,4,8 mod 1033',[u[k]%p for k in (1,2,4,8)])
    assert all(u[k]%p for k in (1,2,4,8))
    total=0
    for n in range(31,321):
        if gcd(n,3)>1:
            continue
        v=signal(n,9)
        C=homogeneous(P,Q,n)
        for (l,g),w in zip(data,W):
            assert bit(C,l)==sum(w[labels(9).index(a)] for a in v)%2
        if all(label(q,9)!=1 for q in prime_list(n) if n%q==0):
            assert v and witness(P,Q,terms(P,Q,n),n)
            total+=1
    assert witness(P,Q,terms(P,Q,p),p)
    print('direct witness checks through 320 on allowed primes',total,'plus index 1033')


def top_projection(l,b):
    m=l**b
    d=(l-1)//2
    # Representatives modulo signs of the Teichmueller factors.
    H=[a for a in labels(m) if pow(a,l-1,m)==1]
    assert len(H)==d
    C=lambda a: sum(4*label(a*t,m)>m for t in H)%2
    return next((a for a in range(1,m,l) if C(a)!=C(a+m//l)),None)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for l in (3,5,7,11,13,17,19,23,29,31):
        print('cosine differences',l,[(b,top_projection(l,b)) for b in (2,3,4)])
    for m in (7,9,27):
        print('reachable nonzero states',m,len(closure(m)))
    assert 4133==4*1033+1 and prime(4133)
    case(16536,4133,[(15193,8094),(2852677,779202)],41)
    case(232,15,[(109,16),(67141,61978)],3)
