"""Compare direct floors and divisor vectors, including nonunit masks."""
from math import gcd
from itertools import combinations_with_replacement


def delta(bits, t, m):
    return [bits[x] ^ bits[t*x % m] for x in range(m)]


def check():
    trials = periods = 0
    for m in range(3, 66, 2):
        U = [x for x in range(1, m) if gcd(x, m) == 1]
        masks = [[j for j in U if m < 4*j < 2*m], list(range(1, m//3+1)),
                 [j for j in range(1, m//2+1) if j%3 != 1]]
        for mask in masks:
            # Bit i of A[x] is the direct test at the i-th unit multiplier.
            A = [sum((sum(j*x*(u if u%2 else u+m)//m-j*x//m for j in mask)%2)<<i
                     for i, u in enumerate(U)) for x in range(m)]
            C = [0]*m
            for d in range(2, m+1):
                if m%d == 0:
                    for y in range(1, d):
                        if gcd(y,d) == 1:
                            C[y*(m//d)] = sum(j*y%d for j in mask) % 2
            H = {t for t in U if not any(delta(A, t, m))}
            for t in U:
                a = 1
                while pow(t, a, m) not in H:
                    a += 1
                B = A
                for i in range(1, len(U)+1):
                    B = delta(B, t, m)
                    if not any(B):
                        break
                assert (not any(B)) == (a & (a-1) == 0)
                if not any(B):
                    assert a < 2*i <= 2*a
                periods += 1
            for s,t in combinations_with_replacement(U, 2):
                Z = delta(delta(C,s,m),t,m)
                const = all(Z[x]==Z[gcd(x,m)] for x in range(1,m))
                assert const == (not any(delta(delta(A,s,m),t,m)))
                trials += 1
    print("joint comparisons", trials, "repeated differences", periods)


if __name__ == "__main__":
    check()
