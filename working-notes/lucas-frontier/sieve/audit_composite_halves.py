"""Independent binary audit. Python 3.10+, no packages or imports from the primary test.

Represent residues by symmetric cyclic polynomials in zeta with indices
coprime to the conductor. Compute L directly on the coefficients of a lift.
Solve y^2+y=b by walking the cycles of exponent doubling. Include all
local choices as free columns in the same system as the unit constraints.
"""
from functools import cache
from math import isqrt,gcd
from itertools import combinations,islice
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



@cache
def cyclo(n):
    f=(1<<n)+1
    for i in range(1,n):
        if n%i:continue
        g=cyclo(i)
        t=0
        while f:
            j=f.bit_length()-g.bit_length()
            assert j>=0
            f^=g<<j
            t^=1<<j
        f=t
    return f

def audit(p, verbose=False):
    factors=[i for i in range(3,p,2) if p%i==0 and all(i%a for a in range(3,isqrt(i)+1,2))]
    assert len(factors)>=2 and all(p%(r*r) for r in factors)
    ids=[j for j in range(1,p//2+1) if gcd(j,p)==1]
    d=len(ids)
    reduced=(1<<p)-1
    phi=cyclo(p)
    one=sum(1<<j for j in range(p) if gcd(j,p)==1)
    mask=(1<<d)-1
    extra=int(p in (21,35))

    def tr(i):
        return (1 << (i % p)) ^ (1 << (-i % p))

    @cache
    def elementary(i):
        for r in factors:
            if i%r==0:
                return sum(elementary((i+j*(p//r))%p) for j in range(1,r))
        return 1<<i
    assert elementary(0)==one

    def standard(x):
        y=x&one
        x^=y
        while x:
            k=x&-x
            y^=elementary((k.bit_length()-1)%p)
            x^=k
        return y

    def fold(x):
        return (x & reduced) ^ (x >> p)

    def mul(x, y):
        acc = 0
        while y:
            b = y & -y
            acc ^= x << (b.bit_length() - 1)
            y ^= b
        return standard(fold(acc))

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
        return min(a,p-a)

    cycles = []
    unused=set(ids)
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
        return sum(1 << j for j,i in enumerate(ids) if condition(i))

    units = [(digit([(0, -1)]), mask)]

    for f in range(3,p+1,2):
        if p%f:continue
        for r in range(3,f,2):
            if gcd(r,f)>1:continue
            x=digit((i*(p//f),1) for i in range(-(r//2),r//2+1))
            v=signs(lambda i: (i*r%(2*f)>f)!=(i%(2*f)>f))
            units.append((x,v))
        if f not in factors:
            a=((p//f)+1)//2
            b=a-1
            x=digit([(a,1),(-a,1),(b,-1),(-b,-1)])
            v=signs(lambda i:folded(i*a)>folded(i*b))
            units.append((x,v))
    all_units = Space(x | (s << p) for x, s in units)
    if verbose:
        print(f'p={p} L={len(Space(x for x,s in units))} signs={len(Space(s for x,s in units))} combined={len(all_units)}/{d}')
    if len(all_units) != d:
        return 'unit rank '+str(d-len(all_units))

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


    q=max(factors)
    base=p//q
    subgroup=[a for a in ids if folded(a)%base in (1,base-1)]
    @cache
    def profiles(i):
        vals=[0]
        perm=sorted(range(d),key=lambda j:folded(ids[j]*i))
        for j in perm:vals.append(vals[-1]^(1<<j))
        return vals
    allowed={}
    for c in [0,-1,1,2,3]:
        # Check all relative pairs against the unit space.
        allowed[c]=list(range(d+1))
        for i in subgroup:
            if c==2:
                x=digit([(0,1),(i,1),(i,1),(-i,1),(-i,1)])
                y=0
            else:
                _,y=linear(c,i)
                x=0
            if i==1:
                x0,y0=x,y
                continue
            allowed[c]=[h for h in allowed[c] if all_units.remainder((x0^x) | ((y0^y^profiles(1)[h]^profiles(i)[h])<<p))==0]
    if allowed[2]:return 'initial 2'

    def curve(c,I):
        U = V = 0
        for i in I:
            x, s = linear(c, i)
            U ^= x
            V ^= s

        for h in allowed[c]:
            if V!=profiles(I[0])[h]^profiles(I[1])[h]^profiles(I[2])[h]^profiles(I[3])[h]:return None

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
        if extra:
            x=digit([(3,1),(-3,1),(4,-1),(-4,-1)])
            s=signs(lambda i:folded(3*i)>folded(4*i))
            cols.append(x | (x<<p) | ((s&(forbid_x^forbid_y))<<(2*p)))
        image = Space(cols)
        if len(image) != 2*d + extra:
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
        assert len(image) <= 2*d + extra + 2*(len(fixed)-1)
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
        result = [outside and len(image) == 2*d + extra + 3*(g-1)]
        if c:
            j = artin(s)
            if j is None:
                result.append(True)
            else:
                shallow = target(square(inverse(j)))
                result.append(shallow is None or bool(image.remainder(shallow)))
        return result


    if extra:
        blocks=[[i for i in subgroup if i%7 in (j,7-j)] for j in range(1,4)]
        opts=[a+b for a,b in combinations(blocks,2)]
        opts.extend(a+[b,e] for a in blocks for b,e in combinations([i for i in subgroup if i not in a],2) if (b+e)%7 and (b-e)%7)
    else:
        opts=list(islice((I for I in combinations(subgroup,4) if len(factors)>2 or all((i+j)%q and (i-j)%q for i,j in combinations(I,2))),25))
    result=[]
    for c in (2,0,1,-1,3):
        passed=['-']*(1+(c!=0))
        for j,I in enumerate(opts,1):
            for i,b in enumerate(modes(c,I)):
                if b and passed[i]=='-':passed[i]=str(j)
            if '-' not in passed:break
        if p==21 and c==3:
            # Direct real cyclotomic norm via the Chebyshev relation.
            # F21(T) F7(T) = F7(T^3-3T).
            a,b=-4,3
            def f7(x,y):return x**3+x*x*y-2*x*y*y-y**3
            assert f7(a,b)!=0 and f7(a**3-3*a*b*b,b**3)==43**2*f7(a,b)
            passed[1]='R' if passed[0]!='-' else '-'
        result+=passed
    return ' '.join(result)


if __name__ == '__main__':
    if not __debug__:raise SystemExit('Run without -O')
    for p in (range(21,int(argv[1])+1,2) if len(argv)==2 else map(int,argv[1:])):
        if any(p%i==0 for i in range(3,isqrt(p)+1)) and all(p%(i*i) for i in range(3,isqrt(p)+1)):
            print(p,audit(p),flush=True)
