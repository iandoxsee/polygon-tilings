"""Rotation cube checks. Python 3.10+, SymPy. Run with assertions enabled."""
from itertools import product
from math import prod
from random import Random
from sympy import primitive_root, primerange, jacobi_symbol, divisors, mobius

rng=Random(20261229)


def weights(r):
    W=1 << (r-1).bit_length()
    out=[W]
    while len(out)<r:
        t=max(out)
        out.remove(t)
        out.extend([t//2]*2)
    return W,sorted(out)


def cube(d, F, x, a):
    W,w=weights(len(a))
    assert (d-1)%(2*W)==0
    t=pow(int(primitive_root(d)),(d-1)//(2*W),d)
    assert pow(t,W,d)==d-1
    ans=[]
    bits=list(product(range(2),repeat=len(a)))
    for B in bits:
        y=[u*pow(t,b*v,d)%d for u,v,b in zip(x,w,B)]
        ans.append(prod(F[prod(pow(u,c-e,d) for u,c,e in zip(y,a,E))%d]
                        for E in bits))
    assert prod(ans)==-1
    return ans


def terms(A,Q,L):
    W=[0,1]
    for j in range(2,L+1):
        W.append((A if j%2 else 1)*W[-1]-Q*W[-2])
    return W


def table(W,Q,d):
    m=abs(W[d])
    assert m%4==3
    F={}
    for u in range(1,d):
        j=u+d*(1-u%2)
        F[u]=int(jacobi_symbol(W[j]*pow(Q,-(j//2),m),m))
    assert all(F[u] and F[u]==-F[d-u] for u in F)
    return F


def check():
    assert __debug__
    raw=seq=direct=0
    for r in range(1,8):
        W,_=weights(r)
        d=next(p for p in primerange(3,200) if (p-1)%(2*W)==0)
        for _ in range(30):
            F={}
            for i in range(1,d//2+1):
                F[i]=rng.choice([-1,1])
                F[d-i]=-F[i]
            cube(d,F,[rng.randrange(1,d) for _ in range(r)],
                 [rng.randrange(1,10**80) for _ in range(r)])
            raw+=1
    for A,Q in [(1,2),(4,5),(3,5),(8,3),(9,7),(2,3)]:
        W=terms(A,Q,4500)
        for d in primerange(5,160):
            if abs(W[d])%4!=3:
                continue
            F=table(W,Q,d)
            for r in range(1,6):
                if (d-1)%(2*weights(r)[0]):
                    continue
                for _ in range(9):
                    cube(d,F,[rng.randrange(1,d) for _ in range(r)],
                         [rng.randrange(1,10**30) for _ in range(r)])
                    seq+=1
            for ps in [(3,5),(3,7),(5,11),(3,5,7),(3,7,11),(3,5,7,11)]:
                if d in ps:
                    continue
                for a in product([1,2,3],repeat=len(ps)):
                    n=prod(p**c for p,c in zip(ps,a))
                    if n>=len(W):
                        continue
                    # Use integer division BEFORE reduction and an independent
                    # full divisor product to check the character formula.
                    num=den=1
                    for j in divisors(n):
                        mu=mobius(n//j)
                        if mu==1:
                            num*=W[j]
                        if mu==-1:
                            den*=W[j]
                    C,rem=divmod(num,den)
                    assert rem==0
                    result=prod(F[prod(pow(p,c-e,d) for p,c,e in zip(ps,a,E))%d]
                                for E in product(range(2),repeat=len(ps)))
                    assert result==jacobi_symbol(C,abs(W[d]))
                    direct+=1
    print('Arbitrary tables, recurrence cubes, integer factors:',raw,seq,direct)


if __name__=='__main__':
    check()
