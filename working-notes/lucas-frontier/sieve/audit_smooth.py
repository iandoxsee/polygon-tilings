"""Finite checks of line decomposition and subgroup-coset independence."""
from math import gcd, lcm, isqrt


def subgroup_check(top):
    m = lcm(*range(1, top + 1))
    basis = {}

    def reduce(v):
        while (j := v.bit_length()) in basis:
            v ^= basis[j]
        return v

    for z in range(top, 0, -1):
        step = m // z
        coset = sum(1 << (step*i) for i in range(z))
        # Translation preserves the span of all larger subgroup cosets.
        assert reduce(coset) != 0
        for j in range(step):
            if v := reduce(coset << j):
                basis[v.bit_length()] = v


def line_check(p,q,K,e,h,g):
    m = p*q
    S = {x for x in range(1, K, e) if x % p}
    assert gcd(h,g) == gcd(h*g,m) == 1
    u = h*pow(g, -1, q) % q
    X = (q + (g if e == 2 else 0))*pow(h,-1,e*g) % (e*g)
    Y = (h*X-q)//g
    tested = 0
    for a in range(1,p):
        if (h*a-q)%p == 0:
            continue
        v = (h-q*pow(a,-1,p))*pow(g,-1,p)%p
        w = u + q*((v-u)*pow(q,-1,p)%p)
        direct = sum(min(w*x%m, -w*x%m) in S for x in S)
        t = (a-X)*pow(e*g,-1,p)%p
        lines = 0
        for z in range(1,1+((h+g)*K-1)//q,e):
            start = (-K-z*Y)//(e*h)+1
            end = min((K-1-z*X)//(e*g),(K-1-z*Y)//(e*h))+1
            lines += len(range(start+(z*t-start)%p,end,p))
        assert lines == direct, (p,q,K,e,h,g,a)
        tested += 1
    return tested


if __name__ == "__main__":
    subgroup_check(10)
    tests = 0
    for p in (11,13,17,19,23):
        for e in (1,2):
            K = e*p*7
            for H in (5,8,10):
                q = next(j for j in range(H*K+1,(H+1)*K)
                         if all(j%d for d in range(2,isqrt(j)+1)))
                for h in range(6*H+1,8*H,2):
                    for g in range(2*H+2,3*H,2):
                        if gcd(h,g)==gcd(h*g,p*q)==1:
                            tests += line_check(p,q,K,e,h,g)
    print("Cosets to order 10 passed,", tests, "overlap counts matched")
