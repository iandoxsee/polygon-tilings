"""Independent quarter-row check, Python 3.10+ and SymPy. Run without -O.

For a binary sum of four centered intervals with steps 1, 2, 2 and 4,
translation by 4 changes at most 2*(4+2+2+1) = 18 positions.
A nonzero functional must hit at least one row in each spanning block.
"""
from collections import Counter
from multiprocessing import Pool
from sympy import primerange, primitive_root
from audit_sparse_steps import columns, divisor, period


def row_ends(A, degree):
    # Append independent rows by reducing on the LOWEST set bit.
    pivots = {}
    last = []
    for x in range(1, len(A)-4):
        y = A[x] ^ A[x+4]
        while y:
            bit = y & -y
            if bit not in pivots:
                pivots[bit] = y
                if len(pivots) == degree:
                    last.append(x)
                    if len(last) == 19:
                        return last
                    pivots.clear()
                break
            y ^= pivots[bit]
    raise AssertionError((len(A), degree, last))


def check(p):
    g = int(primitive_root(p))
    if not g%2:
        g += p
    G = divisor(p, g)
    if G == 1:
        return "full", 0
    if (p-1)//period(G, p//2) >= 128:
        return "period", 0
    return "rows", row_ends(columns(p, g, G), G.bit_length()-1)[-1]


if __name__ == "__main__":
    primes = [int(p) for p in primerange(20000, 104977)]
    assert len(primes) == 7760
    with Pool(4) as pool:
        out = list(pool.imap(check, primes, 8))
    print("primes, cases:", len(out), sorted(Counter(t for t, _ in out).items()))
    print("row primes and final indices:",
          [(p, x) for p, (t, x) in zip(primes, out) if t == "rows"])
    print("maximum last row:", max(x for _, x in out))
