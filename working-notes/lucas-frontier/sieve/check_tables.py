"""Check the printed hand proof using direct lifts and integer arithmetic.
Run with assertions enabled. Requires SymPy and the adjacent seven.md.
"""
from pathlib import Path
import re
from sympy import primerange, isprime, jacobi_symbol


def lift(a, b, p):
    r = a * pow(b, -1, p) % p
    return r if r % 2 else p + r


def floors(r, p, k):
    return sum(r*j//p for j in range(1,k+1))


def check():
    text = Path(__file__).with_name("seven.md").read_text()
    rows = [[t.strip() for t in line.strip("|").split("|")]
            for line in text.splitlines() if re.match(r"^\| [0-9]",line)]
    assert len(rows) == 10
    small = {int(r[0]): r[1:] for r in rows[:2]}
    large = {int(r[0]): r[1:] for r in rows[2:]}
    assert len(small) == 2 and len(large) == 8
    seen = set()
    count = 0
    for p in primerange(29,500):
        q = p - int(p%4 == 3)
        row = large[p%24]
        assert row[0] == f"{5*p%12}, {11*p%24}"
        for k in range(1+p//2):
            def bit(a,b):
                return str(floors(lift(a,b,p),p,k)%2)
            count += 1
            assert small[p%4][k%4] == bit(1,2)+bit(2,1)
            if (k-q)%4 == 0:
                assert int(bit(1,4)) == ((k-q)%8 != 0)
            if (k-q)%8 == 0:
                col = (k-q)%24//8
                assert row[1+col] == bit(1,6)+bit(1,12), (p,k)
                seen.add((p%24,col))
            if (k-q)%24 == 0:
                assert bit(4,1) == bit(4,3)
    assert len(seen) == 24
    print("cutoffs checked",count)
    print("distinct residue and lift pairs",len(seen))

    # Outside the bound, the seven tests need not contradict one another.
    for a,b in [(1,2),(1,4),(1,6),(1,12),(2,1),(4,1),(4,3)]:
        r = lift(a,b,23)
        assert jacobi_symbol(2**r-1,2**23-1) == (-1)**floors(r,23,6)
    u,v = 0,1
    for i in range(23):
        assert i == 0 or u%967 != 0
        u,v = v,v-2*u
    assert u == 967 and isprime(u) and 7%u != 0
    print("p=23 passes at k=6 and e=0, yet U_23(1,2) =",u)


if __name__ == "__main__":
    check()
