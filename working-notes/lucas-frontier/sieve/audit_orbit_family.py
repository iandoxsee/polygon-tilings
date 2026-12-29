"""Independent integer checks of the examples in orbit-family.md."""
from math import gcd, isqrt

M = 126281681
L = (97, 281, 41, 113)
B = (2, 3, 5, 11, 17, 47, 59, 61, 73, 89)


def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))


def symbol(n, l):
    assert n%l
    return 1 if pow(n,(l-1)//2,l) == 1 else -1


def allowed(p):
    a,b,c,d = (symbol(p,l) for l in L)
    return p%7 in (2,3,4,5) and (a != b or (a,b,c,d) == (1,1,1,1))


def check(P,Q,witness):
    assert gcd(P,Q) == 1 and (Q-54990*P*P)%M == 0
    disc = P*P-4*Q
    U = [0,1]
    for j in range(2,301):
        U.append(P*U[-1]-Q*U[-2])
    assert prime(witness) and disc%witness
    assert all(x % witness for x in U[1:55])
    assert U[55]%witness == 0 and U[55]%(witness*witness)
    C, r = divmod(U[55], U[5]*U[11])
    assert not r
    assert [symbol(C,l) for l in L] == [-1,-1,-1,1]
    assert [symbol(11,l) for l in L] == [1,-1,-1,1]
    # Remove every prime from the discriminant or ANY earlier term.
    # Nonsquareness of the remainder certifies a strict witness.
    count = 0
    eligible = [p for p in range(2,301) if prime(p) and p not in L and allowed(p)]
    for n in range(3,301):
        j = n
        for p in eligible:
            while j%p == 0:
                j //= p
        if j==1:
            a = abs(U[n])
            assert a
            for previous in [disc]+U[1:n]:
                while (g := gcd(previous,a)) > 1:
                    a //= g
            assert isqrt(a)**2 != a
            count += 1
    print("P,Q, witness at 55, direct checks", P,Q,witness,count)
    return count


if __name__ == '__main__':
    assert all(prime(p) and allowed(p) for p in B)
    assert all(prime(l) and l%8==1 for l in L)
    tests = [(1,54990,661),(1,54990-M,109),(3449,-8590,2531),(12393,5230,5501)]
    print("total",sum(check(*args) for args in tests))
