"""Direct dual-vector check over Z/4[t,S]/(1+t+t²,1+S^e).
Ian Doxsee used Astra 6.3 extensively. Standard library only.
"""
from functools import lru_cache
from itertools import product
from random import Random

# Entries index 0,1,t,t² in the residue field, in binary order.
# Lift 3 to 1+t (this changes no doubled norm modulo eight).
def run(e):
    n = 2*e
    size = 1 << n
    basis = [1 << j for j in range(n)]

    def terms(a):
        while a:
            bit = a & -a
            yield bit.bit_length()-1
            a ^= bit

    @lru_cache(None)
    def mul(a, b):
        v = 0
        for i in terms(a):
            for j in terms(b):
                v ^= (1, 2, 3)[i%2 + j%2] << (2*((i//2+j//2) % e))
        return v

    def tr(a):
        return (a >> 1) & 1

    def inv(a):
        # a^e is in F4, and is nonzero precisely for units
        v = 1
        for _ in range(3*e - 1):
            v = mul(a,v)
        return v if mul(a,v) == 1 else 0

    def half_norm(w, y):
        # Integer lift before dividing. S^e = -1, Tr(1,t,t²)=(2,-1,-1).
        h = 0
        for i,j,k in product(terms(w), terms(y), terms(y)):
            shift, rem = divmod(i//2 + j//2 + k//2, e)
            if rem == 0:
                h += (-1)**shift * (2,-1,-1,2)[i%2+j%2+k%2]
        assert h % 2 == 0
        return (h//2) % 2

    @lru_cache(None)
    def solve(w):
        # Invert Gram matrix over F2, independently of the adjoint formula.
        rows = [sum(tr(mul(w,mul(a,b))) << j for j,b in enumerate(basis))
                | (a << n) for a in basis]
        for j,a in enumerate(basis):
            k = next(k for k in range(j,n) if rows[k] & a)
            rows[j],rows[k] = rows[k],rows[j]
            for k in range(n):
                if k != j and rows[k] & a:
                    rows[k] ^= rows[j]
        return [r >> n for r in rows]

    @lru_cache(None)
    def bit(w,m):
        dual = sum(tr(mul(mul(w,m),mul(a,a))) << j for j,a in enumerate(basis))
        y = sum(((r & dual).bit_count()%2) << j for j,r in enumerate(solve(w)))
        return half_norm(w,y)

    def check(w,v,m,iv):
        odd = sum(3 << (2*j) for j in range(1,e,2))
        g = mul(v & odd, iv)
        assert bit(w,m) ^ bit(mul(w,v),m) == tr(mul(1 << e,mul(m,g)))

    if e == 2:
        units = [w for w in range(size) if inv(w)]
        cases = list(product(units,units,range(size)))
    else:
        rng = Random(6300+e)
        S, t = 4, 2
        main = mul(t,mul(1 ^ mul(S,3), inv(1 ^ mul(S,t))))
        alt = mul(inv(S),mul(1 ^ mul(1 << 6,t), inv(1 ^ mul(S,t))))
        cases = []
        while len(cases) < 420:
            w,v,m = (rng.randrange(size) for _ in range(3))
            if inv(w) and inv(v):
                cases.extend((w,u,m) for u in [main,alt,v])
    for w,v,m in cases:
        iv = inv(v)
        assert iv
        check(w,v,m,iv)
    print(f"e={e}   {len(cases)} dual-vector comparisons passed")

if __name__ == "__main__":
    for exponent in (2,4,8,16):
        run(exponent)
