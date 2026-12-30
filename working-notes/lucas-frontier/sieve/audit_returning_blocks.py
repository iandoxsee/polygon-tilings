"""Paired levels for all possible returning primes. Python 3.10+."""
from math import gcd, isqrt

def candidates(M, q, tests):
    # q stands for a residue class and need not be prime.
    H = 8*M
    W = [m for m in range(4,H+1,4) if H%m == 0]
    length = H*q//2
    units = [x for x in range(length) if gcd(x,H) == 1]
    full = (1 << length)-1
    alive = full
    for t in tests:
        for a in range(t-1,H,2):
            r = t + q*a
            if gcd(r,H) != 1:
                continue
            target = sum(2*pow(r,-1,q*m)>q*m for m in W)%2
            bits = bytearray((length+7)//8)
            for x in units:
                if (r*x//(H*q) + r*x//H + x//H)%2:
                    bits[x//8] |= 1 << (x%8)
            row = int.from_bytes(bits,'little')
            # Inclusive prefix XOR for all cutoffs at once.
            step = 1
            while step < length:
                row ^= row << step
                step *= 2
            alive &= row if target else ~row
            if not alive:
                return 0
    return alive.bit_count()

def check(M):
    H = 8*M
    for e in (1,-1):
        if candidates(M,2*H+e,[1]) == 0:
            continue
        for u in (8,10):
            if candidates(M,u*H+e,[1,2]):
                return False
    return True

if __name__ == "__main__":
    for M in range(3,89,2):
        if all(M%(p*p) for p in range(3,isqrt(M)+1,2)):
            assert check(M), M
            print(M, "passed",flush=True)
