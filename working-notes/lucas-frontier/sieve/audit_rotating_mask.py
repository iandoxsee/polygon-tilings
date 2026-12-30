"""Run with Python 3.10+ and SymPy, assertions enabled, beside audit_sparse_steps.py."""
from math import gcd
from sympy import primerange, factorint, primitive_root
from audit_sparse_steps import divisor, period


def check(M, q):
    assert q > 12*M*M
    g = int(primitive_root(q))
    # A nonidentity subgroup modulo signs contains one of prime order.
    ws = [pow(g, (q-1)//(2*p), q) for p in factorint((q-1)//2)]
    diff = [0]*len(ws)
    H = (q*M-1)//2
    for K in range(1, H+1):
        if gcd(K, M) == 1:
            x = K % q
            for i, w in enumerate(ws):
                y = w*x % q
                diff[i] ^= (1 << x) ^ (1 << (-x % q)) ^ (1 << y) ^ (1 << (-y % q))
        if K < H:
            assert all(diff), (M, q, K)
        else:
            assert not any(diff)
    return H-1


def example():
    M, q, K = 15, 3067, 3069
    g = q+2
    assert primitive_root(q) == 2
    G = divisor(q, g)
    assert G.bit_length()-1 == 12 and period(G, q//2) == 511
    assert pow(2, 9, 1533) == 512 and pow(2, 18, 1533) == 1
    w = pow(g, 511, q)
    s = w*M % q
    assert (w, s) == (2094, 740)
    F = [0]*q
    for i in range(-K, K+1):
        F[i % q] ^= int(gcd(i, M) == 1)
    assert sum(F[x] ^ F[(x+M)%q] for x in range(q)) <= 16
    assert sum(F[x] ^ F[(x+s)%q] for x in range(q)) == 1752
    assert sum(F[x] ^ F[x+s] for x in range(3, q-2-s)) == 1550
    assert ''.join(map(str, F[3:18])) == '111110100010111'
    assert ''.join(map(str, F[3+s:18+s])) == '010001011111111'


if __name__ == "__main__":
    example()
    pairs = [(M, q) for M in (3, 5, 7, 11, 13, 15, 21, 33, 35)
             for q in list(primerange(12*M*M, 12*M*M+200))[:2]]
    pairs.append((15, 3067))
    print(len(pairs), 'supports,', sum(check(M, q) for M, q in pairs),
          'interior cutoffs, example OK')
