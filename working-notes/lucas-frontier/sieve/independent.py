"""Check all cells against the original Jacobi symbols at actual primes."""
from seven import tests, target, prefix
from sympy import primerange, jacobi_symbol


def main():
    reps = {}
    for p in primerange(193, 2000):
        reps.setdefault(p%48, p)
    assert len(reps)==16
    seen = set()
    n = 0
    for p in reps.values():
        length = p//2
        signatures = [0]*(length+1)
        wanted = 0
        for i,(a,b) in enumerate(tests):
            r = (a*pow(b,-1,p))%p
            if r%2 == 0:
                r += p
            bit = int(jacobi_symbol(2**r - 1, 2**p - 1)==-1)
            assert bit == target(p%48,a,b)
            wanted |= bit<<i
            partial = 0
            for k in range(length+1):
                partial ^= (k*r//p)%2
                signatures[k] |= partial<<i
                z = int(k*4>p)
                assert partial == prefix(p%48,k%24,z,a,b)
                seen.add((p%48,k%24,z))
                n += 1
        for row in signatures:
            assert wanted not in (row, row^signatures[-1])
    assert len(seen)==16*24*2
    print("representatives", sorted(reps.values()))
    print("cells including both orientations", 2*len(seen))
    print("floor comparisons", n)


if __name__ == "__main__":
    main()
