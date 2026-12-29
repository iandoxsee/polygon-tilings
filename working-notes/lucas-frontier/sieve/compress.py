"""Lucas sign certificates. Python 3.10+, standard library.
Inputs are FACTORIZATIONS with distinct prime keys and positive exponents.
No primality testing. A nonempty intersection is inconclusive.
"""
from math import gcd
from fractions import Fraction


def shape(f):
    if not f or any(p<2 or a<1 for p,a in f.items()) or f.get(2)==1:
        raise ValueError("Use N odd or divisible by four, with its prime factorization.")
    q = max(f)
    if len(f)==1:
        return ("pure" if q!=2 else "single"), q
    d = 1
    for p,a in f.items():
        if p==q:
            continue
        if a>q.bit_length():
            return "single",q
        d *= p**a
        if d>q+1:
            return "single",q
    return ("paired" if (q-1)%d==0 or (q+1)%d==0 else "single"), q


def residues(f,primes,r):
    # Parities of occurrences of V/w mod 2r, w squarefree on primes.
    fixed = 1
    for p,a in f.items():
        fixed = fixed*pow(p,a-int(p in primes),2*r)%(2*r)
    vals = {fixed}
    for p in primes:
        vals ^= {p*v%(2*r) for v in vals} if p%2 else doubled(vals,r)
    return vals


def doubled(vals,r):
    out=set()
    for v in vals:
        out.symmetric_difference_update([2*v%(2*r)])
    return out


def target(vals,r,one,two):
    # v=1 would give a spurious upper-half bit; v=2 needs a power-of-2 bit.
    return (sum(2*(-pow(v,-1,r)%r)>r for v in vals)+one+two*((r-1)//2))%2


def lists(rows,half):
    # At a threshold j/r the new bit is the old bit plus
    # endpoint parity plus count of units up to floor(j*V/r).
    events={}
    for i,(r,vals) in enumerate(rows):
        for j in range(1,(r+1)//2 if half else r):
            z=Fraction(j,r)
            flip=sum((v*j)//r for v in vals)%2
            ev=events.setdefault(z,[0,0])
            ev[flip]^=1<<i
    out=[{0},{0}]
    cur=[0,0]
    for z in sorted(events):
        for e in range(2):
            cur[e]^=events[z][1-e]
            out[e].add(cur[e])
    return out


def check(f,R):
    kind,q=shape(f)
    m=f.copy()
    if kind=='paired':
        m[q]-=1
        if not m[q]:
            del m[q]
    tests=[r for r in range(3,R+1,2) if all(gcd(p,r)==1 for p in f)]
    top=[(r,residues(f,m,r)) for r in tests]
    one=all(f[p]==int(p in m) for p in f)
    two=all(f[p]==int(p in m)+int(p==2) for p in f) and 2 in f
    goal=sum(target(v,r,one,two)<<i for i,(r,v) in enumerate(top))
    left=lists(top,True)
    if kind=='paired':
        right=lists([(r,residues(m,m,r)) for r in tests],False)
    elif kind=='pure':
        p=q
        leg=sum((pow(r,(p-1)//2,p)!=1)<<i for i,r in enumerate(tests))
        right=[{0,leg}]*2
    else:
        right=[{0}]*2
    return not any((goal^u) in right[e] for e in range(2) for u in left[e])
