"""Independent binary audit. Python 3.10+, no packages or imports from the primary test.

Represent residues by symmetric cyclic polynomials in zeta with zero
constant coefficient. Compute L directly on the coefficients of a lift.
Solve y^2+y=b by walking the cycles of exponent doubling. Include all
local choices as free columns in the same system as the unit constraints.
"""
from functools import cache
from math import isqrt
from sys import argv


class Space:
    """Row operations pivot on the *lowest* occupied bit."""
    def __init__(self, rows):
        self.pivots = {}
        for x in rows:
            self.add(x)

    def remainder(self, x):
        while x:
            bit = x & -x
            if bit not in self.pivots:
                break
            x ^= self.pivots[bit]
        return x

    def add(self, x):
        r = self.remainder(x)
        if r:
            self.pivots[r & -r] = r

    def __len__(self):
        return len(self.pivots)


def audit(p, verbose=False):
    d = (p - 1) // 2
    phi = (1 << p) - 1
    one = phi ^ 1
    mask = (1 << d) - 1

    def tr(i):
        return (1 << (i % p)) ^ (1 << (-i % p))

    def standard(x):
        return x ^ phi if x & 1 else x

    def fold(x):
        return (x & phi) ^ (x >> p)

    def mul(x, y):
        acc = 0
        while y:
            b = y & -y
            acc ^= x << (b.bit_length() - 1)
            y ^= b
        return fold(acc)

    def square(x):
        return mul(x, x)

    @cache
    def inverse(x):
        a, b, u, v = x, phi, 1, 0
        while a:
            if a == 1:
                y = standard(u)
                assert mul(x, y) == one
                return y
            j = a.bit_length() - b.bit_length()
            if j < 0:
                a, b, u, v, j = b, a, v, u, -j
            a ^= b << j
            u ^= v << j
        raise ZeroDivisionError

    def digit(terms):
        # (sigma(v)-v^2)/2. Every pair of distinct monomials contributes
        # once, and each monomial with coefficient -1 contributes its square.
        seen = num = 0
        for i, sign in terms:
            i %= p
            num ^= fold(seen << i)
            if sign < 0:
                num ^= 1 << ((2*i) % p)
            seen ^= 1 << i
        return mul(standard(num), square(inverse(standard(seen))))

    def folded(i):
        a = i % p
        return p-a if a > d else a

    cycles = []
    unused = set(range(1, d+1))
    while unused:
        a = min(unused)
        cycle = []
        while a in unused:
            cycle.append(a)
            unused.remove(a)
            a = folded(2*a)
        assert a == cycle[0]
        cycles.append(cycle)
    fixed = [sum(tr(i) for i in orbit) for orbit in cycles]

    def artin(b):
        val = 0
        for orbit in cycles:
            flag = 1
            for i in orbit:
                flag ^= (b >> i) & 1
                if flag:
                    val ^= tr(i)
            if flag != 1:
                return None
        assert square(val) ^ val == b
        return val

    def signs(condition):
        return sum(1 << (i-1) for i in range(1, d+1) if condition(i))

    units = [(digit([(0, -1)]), mask)]
    for h in range(1, d):
        x = digit((i, 1) for i in range(-h, h+1))
        s = signs(lambda i: i*(2*h+1) % (2*p) > p)
        units.append((x, s))
    all_units = Space(x | (s << p) for x, s in units)
    if verbose:
        print(f'p={p} L={len(Space(x for x,s in units))} signs={len(Space(s for x,s in units))} combined={len(all_units)}/{d}')
    if len(all_units) != d:
        return 'unit rank'

    def linear(c, j):
        if c == 3:
            return digit([(j,1),(-j,1)]),signs(lambda i:4*folded(i*j)>p)
        if c == 4:
            return digit([(0,-1)]*(3 if p==13 else 1)+[(j,-1),(-j,-1)]*2), signs(lambda i:folded(i*j)<=(5 if p==13 else 6))
        if c == 0:
            return 0, 0
        x = digit([(0, 1), (j, c), (-j, c)])
        s = signs(lambda i: 3*folded(i*j) > p if c == 1 else 6*folded(i*j) < p)
        return x, s

    for c in (0, 1, -1, 4 if p in (13,23) else 2, 3):
        x, s = linear(c, 1) if c != 2 else (digit([(0,1),(1,1),(1,1),(-1,1),(-1,1)]), None)
        # Negation is a unit, hence we may absorb the optional bit
        # into the sign pattern. Check both orientations at fixed x.
        for j in range(d+1):
            initial = (1 << j)-1
            for pattern in (initial, initial ^ mask):
                if pattern != s and not all_units.remainder(x | (pattern << p)):
                    return f'initial {c}'

    def curve(c,I):
        U = V = 0
        for i in I:
            x, s = linear(c, i)
            U ^= x
            V ^= s

        def root(a,b,k,f):
            x, s = U, V
            for i,j in [(a,b),(k,f)]:
                x ^= digit([(i,1),(-i,1),(j,-1),(-j,-1)])
                s ^= signs(lambda h: folded(h*i) > folded(h*j))
            return x, s

        a,b,k,f=I
        dr, sr = root(a,b,f,k)
        dt, st = root(a,k,f,b)
        # Compute t-r, not r-t. The digit formula for the translated
        # second coordinate uses t-r.
        dtr, str_ = root(a,f,k,b)
        # In this ordering (1-4)(3-2) gives t-r.
        forbid_x = forbid_y = 0
        for j in range(d):
            i = 1 << j
            if sr & i and str_ & i == 0:   # r < 0 and t > r
                forbid_y |= i
            elif st & i:                   # t < 0 and t < r
                forbid_x |= i
                forbid_y |= i
            else:
                forbid_x |= i

        cols = [x | ((v & forbid_x) << (2*p)) for x,v in units]
        cols += [(x << p) | ((v & forbid_y) << (2*p)) for x,v in units]
        image = Space(cols)
        if len(image) != 2*d:
            return None

        def pair(R,T,l,n):
            # Directly combine the three half factors l, n, l+n-1.
            dl = R ^ mul(square(one ^ l), dr)
            dn = T ^ mul(square(one ^ n), dt)
            dw = R ^ T ^ mul(square(l ^ n), dtr)
            dsum = dw ^ one ^ square(l)
            return (dl ^ dn) | ((dl ^ dsum) << p)

        for e in fixed:
            image.add(pair(0,0,e,0))
            image.add(pair(0,0,0,e))
        assert len(image) <= 2*d + 2*(len(fixed)-1)
        return pair, image

    def modes(c,I):
        solved = curve(0 if c == 2 else c,I)
        if solved is None:
            return [False]*(1+(c!=0))
        pair, image = solved
        a,b,k,f = [tr(i) if c in (2,4) else inverse(tr(i) ^ (one if abs(c)==1 else 0)) for i in I]
        s = a ^ b ^ k ^ f
        r, t = mul(a ^ b, k ^ f), mul(a ^ k, b ^ f)

        def target(scale):
            R,T = mul(r,scale),mul(t,scale)
            l,n = artin(R),artin(T)
            return None if l is None or n is None else pair(R,T,l,n)

        deep = target(one)
        outside = deep is None or bool(image.remainder(deep))
        g = len(fixed)
        try:
            if g > 1 or c:
                step = square(inverse(s))
        except ZeroDivisionError:
            return [False]*(1+(c!=0))
        if g > 1:
            # Let each component toggle the shallow root independently.
            # Solve afresh after the scale changes instead of using L,N.
            for e in fixed:
                direction = target(mul(step,e))
                assert direction is not None
                image.add(direction)
        result = [outside and len(image) == 2*d + 3*(g-1)]
        if c:
            j = artin(s)
            if j is None:
                result.append(True)
            else:
                shallow = target(square(inverse(j)))
                result.append(shallow is None or bool(image.remainder(shallow)))
        return result

    result=[]
    for c in [2,0,1,-1,3]+([4] if p in (13,23) else []):
        bits=modes(c,(1,2,3,4))
        for i,b in enumerate(bits):
            if b:result.append('1')
            elif p==17 and c==3 and i==1 and modes(c,(1,2,3,6))[1]:
                assert not modes(c,(1,2,3,5))[1]
                result.append('3')
            else:result.append('-')
    return ' '.join(result)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    args = argv[1:]
    verbose = '--ranks' in args
    if verbose:
        args.remove('--ranks')
    candidates = range(11, int(args[0] if args else 251)+1, 2) if len(args)<2 else map(int,args)
    for p in candidates:
        if p>=11 and all(p%i for i in range(2,isqrt(p)+1)):
            print(p,audit(p,verbose),flush=True)
