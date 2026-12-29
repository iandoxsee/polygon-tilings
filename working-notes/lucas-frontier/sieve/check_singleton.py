"""Numerical illustrations of singleton-note.md, independent of the proof."""
from math import gcd


def test(h,q):
    divs = [d for d in range(1,h+1) if h%d == 0]
    F = [sum(2*(a*d%q) > q for d in divs)%2 for a in range(q)]
    G = [F[a]^F[a*pow(2,-1,q)%q] for a in range(q)]
    for L, bits in [(h,F),(2*h,G)]:
        freq = [0]*q
        for j in range(1,L):
            if gcd(j,L)==1:
                freq[(-j)%q] ^= 1
        for a in range(q):
            assert bits[a]^bits[(a+L*pow(2*h,-1,q))%q] == freq[2*h*a%q]
        assert len(set(bits[1:]))==2


if __name__ == "__main__":
    assert __debug__
    n = 0
    for q in range(7,201,2):
        if any(q%p==0 for p in range(2,q)):
            continue
        for h in range(3,2*q,2):
            if any(h%(p*p)==0 for p in range(2,h)):
                continue
            if any(h%p==0 and all(p%i for i in range(2,p)) for p in range(q,h+1)):
                continue
            test(h,q)
            n += 1
    print(n, "pairs")
