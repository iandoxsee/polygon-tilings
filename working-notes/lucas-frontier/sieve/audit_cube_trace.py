"""Checks for cube-trace.md. Standard Python 3, with assertions enabled."""


def trial(q, m):
    """Unrestricted two-prefix equation using the projected reference."""
    M = m//3
    assert q%3

    def bits(r):
        return (2*pow(r,-1,m)>m) ^ (2*pow(r,-1,M)>M)

    tests = [r for r in range(1,2*m,2) if r%3]
    ref = sum((bits(r*q)^bits(q))<<k for k,r in enumerate(tests))
    first = {0}
    second = {ref}
    a,b = 0,ref
    for j in range(1,(m+1)//2):
        if j%3:
            a ^= sum(((r*j//m)%2)<<k for k,r in enumerate(tests))
            b ^= sum(((r*j*q//m + j*q//m)%2)<<k for k,r in enumerate(tests))
            first.add(a)
            second.add(b)
    return bool(first & second)


def binary(m):
    """Use F2[t]/Phi_m(t) with x=t+1/t."""
    M = m//3
    poly = 1 + (1<<M) + (1<<(2*M))

    def mul(a,b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >> (2*M):
                a ^= poly
        return c

    def power(x,k):
        y = 1
        while k:
            if k&1:
                y = mul(y,x)
            x = mul(x,x)
            k >>= 1
        return y

    def inv(x):
        y = power(x,(1<<M)-2)
        assert mul(x,y) == 1
        return y

    def trace(x):
        y = 0
        for _ in range(M):
            y ^= x
            x = mul(x,x)
        assert y in (0,1)
        return y

    x = 2 ^ power(2,m-1)
    w = inv(x^1)
    z = power(x,3)^x
    assert trace(z)==0 and trace(inv(z))==1
    assert trace(power(x,6)) == 0
    assert trace(power(w,3)) == 1
    V = w ^ mul(w,w)
    assert trace(power(V,3)) == 1
    assert trace(power(V^mul(x,x),3)) == 0
    for t,goal in [(w,1),(w^mul(x,x),power(z,3)^mul(z,z)^1)]:
        u = power(t,1<<(M//3))
        v = power(u,1<<(M//3))
        assert t^u^v == 0
        assert mul(t,u)^mul(t,v)^mul(u,v) == inv(z)
        assert mul(t,mul(u,v)) == mul(goal,inv(z))
    print("binary field passed",m)


if __name__ == "__main__":
    for m in (27,81,243):
        collisions = [q for q in range(1,m,2) if q%3 and trial(q,m)]
        print("m, collisions among odd representatives up to sign",m,collisions)
        assert collisions == ([19] if m==27 else [])
        assert all(q%(m//3) in (1,m//3-1) for q in collisions)
    for m in (27,81,243,729):
        binary(m)
