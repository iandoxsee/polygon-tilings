"""Recheck the local degree table and construct a mixed-order CRT certificate."""
from math import comb, gcd, isqrt

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def bit(a, ell):
    v = pow(a, (ell-1)//2, ell)
    assert v in (1, ell-1)
    return int(v != 1)


def row(P, Q, ell, k, c):
    rank = 2**k
    scale = 2**max(c-1, 0)
    assert prime(ell) and gcd(ell, Q*(P*P-4*Q)) == 1
    u = [0, 1]
    for _ in range(2*rank):
        u.append((P*u[-1]-Q*u[-2]) % ell)
    assert u.index(0, 1) == rank
    D = rank//scale
    result = []
    for x in range(D//2):
        i = scale*pow(5, x, 2*D)
        result.append(bit(u[i] if not c else 2*u[i+1]-P*u[i], ell))
    return result


def degree(f):
    for d in range(len(f)):
        if all(f):
            return d
        if not any(f):
            return -1
        f = [a ^ b for a,b in zip(f, f[1:]+f[:1])]
    raise AssertionError("not a dyadic period")


def check_table():
    for P,Q,ell,k,expected in [
        (56,15,193,6,[15,15,7,3]), (56,15,257,7,[30,30,14,6,2]),
        (6,5,17,4,[3,3]), (6,5,641,6,[15,15,7,3]),
        (6,5,769,7,[31,31,15,7,3]), (6,5,257,8,[62,62,30,14,6,2]),
        (4,3,17,4,[3,3]), (4,3,257,8,[62,62,30,14,6,2]),
        (5,4,641,5,[7,7,3]), (2,-1,257,6,[14,14,6,2]),
        (3,2,257,4,[2,2]), (3,2,641,6,[15,15,7,3]),
        (3,2,6700417,6,[15,15,7,3]),
        (1,2*171**2,257,4,[2,2]),
    ]:
        got = [degree(row(P,Q,ell,k,c)) for c in range(len(expected))]
        assert got == expected
        print((P,Q), ell, k, got)
    for c in (0,1):
        a,b = (row(3,2,l,6,c) for l in (641,6700417))
        assert degree([u^v for u,v in zip(a,b)]) == 8
    print("Combined degree 8 for c=0,1")



def orbit_audit(units, basis):
    # Explore all lists of residue multipliers from the identity. On the
    # folded group any translate just permutes the coordinates.
    def step(mask, j):
        v = mask
        while mask:
            b = mask & -mask
            v ^= j[b.bit_length()-1]
            mask ^= b
        return v
    def folded(x):
        r = x%144
        return min(r,144-r)
    perms = [[1<<units.index(folded(a*x)) for x in units] for a in units]
    t = perms[units.index(49)]
    seen = {1}
    queue = [1]
    for v in queue:
        if v:
            assert step(v,t)
            assert any((r&v).bit_count()%2 for r in basis.values())
        for a,j in zip(units,perms):
            value = step(v,j)
            if a%9 not in (1,8):
                assert bool(value)==bool(v)
            if value not in seen:
                seen.add(value)
                queue.append(value)
    print("Reachable products including zero",len(seen))


def norm_audit():
    # Signs only. For D(r)=sin(5*pi*r/M)/sin(pi*r/M) use integer floors.
    for h in range(3,8):
        for b in range(2,6):
            L = 3**b
            M = L*2**h
            def cosine(y):
                z = 4*(y%L)
                return L < z < 3*L
            for y in range(1,L):
                if not y%3:
                    continue
                js = [j for j in range(y,M,L) if j%2]
                u = y*pow(4,-1,L)
                want = cosine(u)^cosine(5*u)
                assert sum(5*j//M for j in js)%2 == want
    print("Fiber sign identity checked for h=3..7, b=2..5")


def mixed_certificate():
    # h=4, b=2. Fold only the simultaneous sign, retaining 24 coordinates.
    M = 144
    units = [j for j in range(1,M//2) if gcd(j,M)==1]
    def log(j,base,mod,size):
        return next(i for i in range(size)
                    if (j-pow(base,i,mod)) % mod == 0 or (j+pow(base,i,mod)) % mod == 0)
    coords = [(log(j,5,16,4),log(j,2,9,3)) for j in units]
    assert len(units)==24 and len(set(coords))==12
    targets = [sum(((comb(x,d)%2)*int(y!=s))<<i for i,(x,y) in enumerate(coords))
               for d in range(4) for s in range(3)]
    # Span the whole component of words of even sum on each order-three orbit.
    for i,j in enumerate(units):
        v = j*49 % M   # 49 = 1 mod 16, order three mod 9
        targets.append((1<<i) ^ (1<<units.index(min(v,M-v))))
    basis = {}
    def reduce_word(word):
        while word and word.bit_length() in basis:
            word ^= basis[word.bit_length()]
        return word
    P, Z, modulus = 0,0,1
    for ell in range(2*M+1, 100000, 2*M):
        if not prime(ell):
            continue
        for a in range(2,ell):
            z = pow(a,(ell-1)//(2*M),ell)
            g = z*z % ell
            if pow(g,M//2,ell)==1 or pow(g,M//3,ell)==1:
                continue
            assert pow(g,M,ell)==1
            residue = (z+pow(z,-1,ell)) % ell
            assert (residue**2*g-(1+g)**2)%ell==0
            word = sum(bit(1-pow(g,j,ell),ell)<<i for i,j in enumerate(units))
            v = reduce_word(word)
            if not v:
                continue
            basis[v.bit_length()] = v
            P += modulus*((residue-P)*pow(modulus,-1,ell)%ell)
            # P=1, Q=2Z^2 gives the very same ratio if 2Z^2*residue^2=1.
            w = next(i for i in range(1,ell) if 2*i*i % ell == 1)
            zres = w*pow(residue,-1,ell) % ell
            assert (g-2*zres**2*(1+g)**2) % ell == 0
            Z += modulus*((zres-Z)*pow(modulus,-1,ell)%ell)
            modulus *= ell
            print("ell, g, P mod ell",ell,g,residue)
            break
        if all(not reduce_word(t) for t in targets):
            orbit_audit(units,basis)
            print("Mixed certificate dimension",len(basis))
            print("Q=1, P =", P, "mod", modulus)
            print("P=1, Q=2Z^2, Z =", Z, "mod", modulus)
            return
    raise AssertionError("insufficient rows")


if __name__ == "__main__":
    norm_audit()
    check_table()
    mixed_certificate()
