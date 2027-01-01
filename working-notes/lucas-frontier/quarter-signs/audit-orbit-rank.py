"""Independent audit of the exact rank equivalence in composite-orbit.md."""
from math import gcd, lcm, prod
from itertools import product
from sympy import factorint, primitive_root, cyclotomic_poly, resultant, symbols

x = symbols('x')


def units(n):
    return [j for j in range(1,n) if gcd(j,n) == 1]


def v2(a):
    assert a
    return (a & -a).bit_length()-1


def quotient(n,J):
    # Odd characters, one representative per Galois orbit.
    primes = list(factorint(n))
    logs = [{pow(int(primitive_root(p)), k, p): k for k in range(p-1)}
            for p in primes]
    seen = set()
    active, whole = 0, 2
    # Enumerate odd-order characters trivial on at least one D_l.
    # Exponents here are for the cyclic local character groups.
    obstructed=set()
    def oddpart(a):
        return tuple(b % ((p-1)>>v2(p-1)) for p,b in zip(primes,a))
    for a in product(*(range(0,p-1,1<<v2(p-1)) for p in primes)):
        h=lcm(*((p-1)//gcd(b,p-1) for p,b in zip(primes,a)))
        def trivial(j):
            return sum((b*h//(p-1))*log[j%p] for p,b,log in zip(primes,a,logs) if b)%h==0
        if not all(trivial(j) for j in J) and any(
                b==0 and trivial(p) for p,b in zip(primes,a)):
            obstructed.add(oddpart(a))
    found=set()
    primitive_gain=0
    for a in product(*(range(p-1) for p in primes)):
        if sum(a) % 2 == 0 or a in seen:
            continue
        c = prod(p for p,b in zip(primes,a) if b)
        h = lcm(*((p-1)//gcd(b, p-1) for p,b in zip(primes,a)))
        for u in units(h):
            seen.add(tuple(b*u % (p-1) for p,b in zip(primes,a)))

        def power(j):
            return sum((b*h//(p-1))*log[j%p] for p,b,log in zip(primes,a,logs) if b) % h

        coeffs = [0]*h
        for j in units(c):
            coeffs[power(j)] += j
        poly = sum(cj*x**j for j,cj in enumerate(coeffs))
        gain = v2(abs(int(resultant(cyclotomic_poly(h,x), poly, x)))) - len(units(h))
        whole += gain
        if any(power(j) for j in J):
            assert gain >= 0
            active += gain
            if c==n:
                packet={oddpart(tuple(b*u % (p-1) for p,b in zip(primes,a))) for u in units(h)}
                if packet & obstructed:
                    assert packet <= obstructed and gain >= len(packet)
                    found |= packet
                    primitive_gain += gain
    assert 2*len(seen) == len(units(n))
    assert found==obstructed and active>=primitive_gain>=len(obstructed)
    return whole, active, len(obstructed)


def audit(n,k):
    mod = sum((int(a)%2)<<i for i,a in enumerate(
        reversed(cyclotomic_poly(n,x,polys=True).all_coeffs())))
    J = {pow(k,2*j,n) for j in range(n)}
    assert len(J)%2 and len(J)>1 and gcd(n,k)==1
    rows = {}
    for a in units(n):
        # Geometric derivative identity for the digit, no inversion.
        r = 0
        for b in J-{1}:
            for i in range(1,n,2):
                r ^= 1 << (a*b*i % n)
        while r.bit_length() >= mod.bit_length():
            r ^= mod << (r.bit_length()-mod.bit_length())
        while r and r.bit_length() in rows:
            r ^= rows[r.bit_length()]
        if r:
            rows[r.bit_length()] = r
    d = len(units(n))//2
    bad = []
    for l in factorint(n):
        powers = {s*pow(l,i,n//l) % (n//l) for i in range(n) for s in (1,-1)}
        if any(a%(n//l) not in powers for a in J):
            bad.append(l)
    total, relative, lower = quotient(n,J)
    assert (len(rows)==d-d//len(J)) == (not bad and not relative)
    assert (len(rows)==d-d//len(J)) == (relative==0)
    assert bool(bad)==bool(lower)
    print(n,k,len(J),len(rows),d-d//len(J),total,relative,lower,bad)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("N k |J| rank target v2(h-) relative lower-bound bad-primes")
    for case in [(57,2),(93,7),(111,7),(143,3),(285,14),(429,16),
                 (483,4),(555,16),(77,4),(209,8),(91,3)]:
        audit(*case)
