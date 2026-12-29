"""Exact finite certificate for signed-cycle.md. Python 3, no packages."""
from math import isqrt

R = 840
L = (13,41,29,281,113,2729,421,701,337,10753,2309,41161)
T = (1,2,4)
S = (2,3,5)


def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


def bit(n,l):
    a = pow(n,(l-1)//2,l)
    assert a in (1,l-1)
    return int(a!=1)


def vector(n):
    return sum(bit(n,l)<<i for i,l in enumerate(L))


def phase_set(h):
    # Exact closure under multiplication by primes of h, including the empty product.
    ans = {1}
    queue = [1]
    while queue:
        j = queue.pop()
        for p in S:
            if h%p==0 and (t:=p*j%R) not in ans:
                ans.add(t)
                queue.append(t)
    return sorted(ans)


def cert():
    assert len(set(L))==len(L)
    assert all(prime(l) and l%4==1 and R%l for l in L)
    U = [0,1]
    for j in range(2,R+2):
        U.append(U[-1]-2*U[-2])
    assert all(U[R]%l==0 for l in L)
    assert vector(U[R+1])==0
    f = {j:vector(U[j]) for j in range(1,R) if j%7}
    two = vector(2)
    assert all(f[R-j]==v^(two if j%2 else 0) for j,v in f.items())
    lifts = [next(t for t in range(1,R,120) if t%7==a) for a in T]
    out = set()
    count = 0
    for h in range(1,31):
        if 30%h: continue
        for e in phase_set(h):
            count += 1
            w = [0]*3
            for d in range(1,h+1):
                if h%d: continue
                for i,t in enumerate(lifts):
                    w[i] ^= f[d*e*t%R]
            for v in w:
                z = v^w[0]^w[1]^w[2]
                assert z != 0
                if h in (1,2) and e==1:
                    assert z != two
                out.add(z)
    print("states, excluded vectors, permitted vectors",count,len(out),2**len(L)-len(out))
    assert len(out)==283
    return out


def eligible(p,out):
    return (p%R in (121,361,479,719) and p not in L and prime(p)
            and vector(p) not in out)


if __name__=="__main__":
    out=cert()
    print("first primes",[p for p in range(2,2500) if eligible(p,out)])
