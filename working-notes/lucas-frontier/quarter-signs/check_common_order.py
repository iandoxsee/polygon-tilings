"""Independent checks for the common-order argument. Standard Python 3.10+."""
from math import gcd, isqrt
from collections import Counter
from check_transfer import primes, terms, witness
from check_five_ratios import passes


def prime_list(n):
    sieve = bytearray([1])*(n+1)
    for i in range(2, isqrt(n)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes(1+(n-i*i)//i)
    return [i for i in range(2, n+1) if sieve[i]]


def divide(p, r, q):
    h = (p-1)//r
    if pow(q, h, p) != 1:
        return 'project'
    if (q-1) % r:
        return 'retain'
    return 'obstruction'


def rank(p, h):
    # Independent of a primitive root or discrete logs. Classify by rth powers.
    r = (p-1)//h
    labels = sorted({pow(i, r, p) for i in range(1, p)})
    assert len(labels) == h
    idx = {a: i for i, a in enumerate(labels)}
    rows = {}
    for x in range(1, p-1):
        b, c = (2*x+1) % p, x+1
        if not b:
            continue
        y = (x, b, x*pow(b, -1, p), c, b*pow(c, -1, p))
        row = sum(1 << (i*h+idx[pow(z, r, p)]) for i, z in enumerate(y))
        while row:
            j = row & -row
            if j not in rows:
                rows[j] = row
                break
            row ^= rows[j]
        if len(rows) == 5*h-6:
            break
    return len(rows)


def local_checks():
    ps = prime_list(10000)
    tested = Counter()
    conflicts = []
    for p in ps[3:]:
        r = max(primes(p-1))
        if r < 5 or r**3 <= p*p:
            continue
        h = (p-1)//r
        tested['large factor'] += 1
        # Six universal kernel dimensions: four constants and two slopes.
        assert rank(p, h) == 5*h-6, (p, h)
        assert passes(p, h)
        if any(pow(s, h, p) == 1 for s in range(2, p) if s**3 <= p):
            continue
        tested['small inputs pass'] += 1
        bad = [q for q in ps if q < p and q != 2 and divide(p,r,q) == 'obstruction']
        if bad:
            conflicts.append((p,r,bad))
        else:
            tested['all smaller primes allowed'] += 1
            tested['need retention'] += any(divide(p,r,q) == 'retain'
                                             for q in ps if 2 < q < p)
    print('Primes 7..10000, finite rank test', dict(tested))
    assert conflicts == [(1031,103,[619])]
    # Switch to the smaller prime when both occur. The new prime must work
    # with all the other index primes, up to and including the original one.
    assert rank(619,6)==24 and passes(619,6)
    assert all(pow(s,6,619)!=1 for s in range(2,11))
    assert all(divide(619,103,q)!='obstruction' for q in ps if 2<q<=1031 and q!=619)
    print('Switched from 1031 to 619 in the sole conflict, 380 largest primes covered')
    for p,r in [(29,7),(31,5),(41,5),(43,7),(71,7)]:
        h = (p-1)//r
        assert rank(p,h)==5*h-6
        roles = Counter(divide(p,r,q) for q in ps if 2 < q < p)
        print('p r h', p,r,h,dict(roles))
    assert divide(29,7,17) == 'retain' and divide(29,7,3) == 'project'
    assert all(pow(s,4,29) != 1 for s in range(2,12))


def floor_check(m, t, extra):
    # Direct quarter floors. Use all residues and apply every difference
    # to the vector itself. Nonconstant within a gcd class means a valid u.
    quarter = [j for j in range(1, (m+1)//2) if 4*j>m and gcd(j,m)==1]
    bit = [sum((2*x*j)//m for j in quarter) % 2 for x in range(m)]
    for s in (t, *extra):
        bit = [b ^ bit[(s*x)%m] for x,b in enumerate(bit)]
    seen = {}
    for x in range(1,m):
        if seen.setdefault(gcd(x,m), bit[x]) != bit[x]:
            return True
    return False


def sweep():
    count = 0
    for p,r,q,u in [(29,7,17,3),(31,5,5,3),(41,5,3,7),(43,7,7,3),(71,7,5,3)]:
        assert divide(p,r,q) == 'retain' and divide(p,r,u) == 'project'
        h = (p-1)//r
        assert pow(2,h,p)!=1
        # The list has repeated factors and includes all allowed small primes.
        S = tuple(s for s in prime_list(80) if s%2 and s not in (p,q,u)
                  and pow(s,h,p)!=1)
        for t in (2,4,8):
            for m in (p, p*q, p*u, p*q*u):
                assert floor_check(m,t,S*2), (m,t)
                count += 1
    # Check that the coefficient-uniform obstruction really cancels.
    for m in (31,35,37,41,49,77,105):
        s = next(s for s in prime_list(50000) if s % (4*m) == 1)
        assert not floor_check(m,2,(s,))
        p = 4*(s+1)
        assert witness(p,s,terms(p,s,m),m)
    print('Direct successful floor tests', count, 'intentional misses with actual witnesses', 7)


def terms_check():
    # All four arithmetic rows at the first example, including negative Q.
    tally=Counter()
    for p in range(2,31,2):
        for q in range(-23,24,2):
            if gcd(p,q)!=1 or p*p<=4*q:
                continue
            if q>0 and (p%4==0 or q%4==3):
                row='A' if p%4==0 else 'D'
                value=q
            elif q<0 and p%4==2:
                row='B' if q%4==1 else 'C'
                value=-q*((p//2)**2-q)
            else:
                continue
            for n in (29,58,116,29*3,29*17):
                if any(n%s and pow(s,4,29)==1 for s in primes(value) if s%2):
                    continue
                assert witness(p,q,terms(p,q,n),n)
                tally[row]+=1
    print('Lucas recurrence checks by row', dict(tally))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    local_checks()
    sweep()
    terms_check()
