"""Finite certificates for states.md. Standard Python 3, run with assertions enabled."""
from math import gcd, isqrt

REAL = (13, 41, 97, 127, 503, 3067)
COMPLEX = (29, 83, 251, 419, 503, 1049, 49139, 15329, 519793, 164093)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def bit(y, l):
    a = pow(y, (l-1)//2, l)
    assert a in (1, l-1)
    return int(a != 1)


def mask(y, tests):
    return sum(bit(y, l) << i for i, l in enumerate(tests))


def seed(P, Q, R, tests):
    w = [0, 1]
    for _ in range(R):
        w.append(P*w[-1]-Q*w[-2])
    assert len(set(tests)) == len(tests)
    for l in tests:
        assert prime(l) and l > 2 and P % l and w[R] % l == 0
        assert bit(w[R+1], l) == 0
    return tuple(mask(w[i], tests) if i % 7 else 0 for i in range(R))


def closure(initial, steps):
    todo = list(initial)
    seen = set(todo)
    while todo:
        x = todo.pop()
        for op in steps:
            y = op(x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def certificate(P, Q, R, tests, count, exceptions):
    f = seed(P, Q, R, tests)
    forbidden = {0, mask(-1, tests)}
    indices = [j for j in range(R) if j % 7]

    def step(p):
        coords = [(p*j) % R for j in range(R)]
        return lambda v: tuple(x ^ v[t] for x, t in zip(v, coords))

    ops = [step(p) for p in range(R) if gcd(p,R)==1 and 2 <= p%7 <= 5]
    states = closure((op(f) for op in ops), ops)
    assert len(states) == count
    bad = set()
    for h in (1, 2, 3, 6):
        def apply(v):
            for p in (2, 3):
                if h % p == 0:
                    v = step(p)(v)
            return v
        values = {y for v in states for j,y in enumerate(apply(v))
                  if j%7 and gcd(j,6//h)==1}
        assert not values & forbidden
        residues = closure([1], [lambda x,p=p: x*p%R for p in (2,3) if h%p==0])
        z = apply(f)
        for j in residues:
            assert j in indices
            if z[j] in forbidden:
                bad.add((h,j))
        print(P,Q,"states",len(states),"h",h,"outputs",len(values))
    assert bad == exceptions
    print("small-prime exceptions",sorted(bad))


if __name__ == "__main__":
    assert __debug__
    certificate(33,128,84,REAL,26,{(1,1),(3,1)})
    certificate(1,6,168,COMPLEX,1566,{(1,1),(2,1),(2,4)})


def factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return out + ([n] if n > 1 else [])


def survivors(limit):
    # The coefficient pair (1,6) only. We keep q | Delta separately.
    f = seed(1,6,168,COMPLEX)
    out = []
    for q in range(5,limit+1):
        if not (2 <= q%7 <= 5 and prime(q)):
            continue
        if q == 23:
            out.append(q)
            continue
        a, b = 0, 1
        for H in range(1,q+2):
            a,b = b,(b-6*a)%q
            if not a:
                break
        assert a == 0 and H % q != 0
        ps = factors(H)
        if not all(2 <= p%7 <= 5 for p in ps):
            continue
        assert q not in COMPLEX
        targets = {mask(q,COMPLEX),mask(-q,COMPLEX)}
        divisors = [1]
        rad = 1
        for p in ps+[q]:
            divisors += [d*p for d in divisors]
            rad *= p
        for s in closure([H*q//rad % 168],[lambda j: j*q%168]):
            w = 0
            for d in divisors:
                w ^= f[d*s%168]
            if w in targets:
                out.append(q)
                break
    return out


if __name__ == "__main__":
    remaining = survivors(5000)
    print("surviving q through 5000",remaining)
    assert remaining == [23,163,2069,4799]


def extra(q,H,L):
    # Verify all exponents at a surviving H*q^a using fresh test primes.
    if q == 23:
        assert H == 1
    else:
        a,b = 0,1
        for j in range(1,H+1):
            a,b = b,(b-6*a)%q
            assert (a == 0) == (j == H)
    ds = [1]
    s = H
    for p in factors(H)+[q]:
        ds += [p*d for d in ds]
        if p != q:
            s //= p
    periods = []
    tables = []
    for l in L:
        assert prime(l) and l%4 == 1 and l != q
        w = [0,1]
        while w[-1]:
            w.append((w[-1]-6*w[-2])%l)
        r = 2*(len(w)-1)
        while len(w) <= r+1:
            w.append((w[-1]-6*w[-2])%l)
        assert w[r] == 0 and bit(w[r+1],l) == 0
        periods.append(r)
        tables.append(w)
    start = tuple(s%r for r in periods)
    states = closure([start],[lambda z: tuple(t*q%r for t,r in zip(z,periods))])
    for z in states:
        mismatch = False
        for t,r,w,l in zip(z,periods,tables,L):
            v = bit(q,l)
            for d in ds:
                v ^= bit(w[d*t%r],l)
            mismatch |= bool(v)
        assert mismatch
    print("extra",q,H,L,len(states))


if __name__ == "__main__":
    extra(23,1,[5])
    extra(163,81,[13])
    extra(2069,207,[13])
    extra(4799,2400,[29,61])
