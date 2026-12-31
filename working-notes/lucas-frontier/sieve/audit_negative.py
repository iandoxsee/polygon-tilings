"""Independent checks on negative Q and arbitrary stride transfer.
The only imports are Python's standard library. All divisibility and
multiplicity checks work on exact integers without factoring Lucas terms.
Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd, isqrt, prod
from collections import Counter


def strip(term, old):
    """Remove the entire prime support of old from a nonzero positive term."""
    assert term > 0 and old > 0
    while (g := gcd(term, old)) > 1:
        term //= g
        old = g
    return term


def sequence(P, Q, stop):
    us = [0, 1]
    for _ in range(2, stop+1):
        us.append(P*us[-1] - Q*us[-2])
    return us


def kernel(x):
    """Odd squarefree part, computed by independent trial removal."""
    assert x > 0
    while not x % 2:
        x //= 2
    t = 3
    while t*t <= x:
        while not x % (t*t):
            x //= t*t
        t += 2
    return x


def check_negative():
    end = 72
    all_checks, cases, reduced = Counter(), Counter(), Counter()
    failures = Counter()
    examples = {}
    # Include both signs of P, P=1, and the special square-discriminant
    # families w²-4|Q|=P², not just randomly chosen coefficients.
    inputs = {(p,-q) for p in range(-65,66,2) for q in range(4,257,4)
              if q%16 and gcd(p,q)==1}
    for d in (4,8,12,24):
        for u in range(1,12,2):
            q = d*u*u
            for s in (-1,1):
                inputs.add((s*(q-1), -q))
    div = {n: [d for d in range(2,n) if n%d==0] for n in range(2,end+1)}
    for P,Q in sorted(inputs):
        D = P*P - 4*Q
        assert gcd(P,Q) == gcd(D, -Q) == 1 and Q < 0 and Q%4 == 0 and Q%16
        k = kernel(-Q*D)
        assert k == kernel(-Q) * kernel(D) and kernel(D)%4 == 1
        v = 2 if Q%8 else 3
        cases[v] += 1
        cut = 13 if v==2 else 25
        us = sequence(P,Q,end)
        old = D
        blocks = {}
        for n in range(2,end+1):
            x = abs(us[n])
            fresh = strip(x,old)
            old *= x
            failure = isqrt(fresh)**2 == fresh
            blocks[n],r = divmod(x,prod(blocks[d] for d in div[n]))
            assert not r
            if n > 3:
                assert failure == (isqrt(blocks[n])**2 == blocks[n])
                if failure:
                    assert gcd(blocks[n],n)==1
            all_checks[v] += 1
            if failure:
                failures[(v,n)] += 1
                examples.setdefault((v,n),(P,Q,n,fresh,k))
            if k in (1,3) and n >= cut:
                reduced[v] += 1
                assert not failure, (P,Q,n,k)
    print('Negative Q pairs by valuation',dict(cases))
    print('All tests at 2..72',dict(all_checks))
    print('Tests at D0 in {1,3} above the four-family cutoffs',dict(reduced))
    print('Observed exceptions (v2,n), including below the cutoffs',sorted(failures.items()))
    print('Examples (P,Q,n,fresh,D0)',list(examples.values()))


def check_powers():
    steps = [1,2,3,4,5,7,8,11,13,16,19]
    end = 18
    count = 0
    for d0,cut in [(4,13),(8,25),(12,13),(24,25)]:
        for u in (1,3,5):
            Q = d0*u*u
            for p in range(isqrt(4*Q)+1,isqrt(4*Q)+11):
                if gcd(p,Q)!=1:
                    continue
                for P in (p,-p):
                    us = sequence(P,Q,max(steps)*end+1)
                    vs = [2,P]
                    for _ in range(2,max(steps)+1):
                        vs.append(P*vs[-1]-Q*vs[-2])
                    delta = P*P-4*Q
                    fresh = {}
                    old = delta
                    for m in range(2,max(steps)*end+1):
                        if any(m%d==0 and 2 <= m//d <= end for d in steps):
                            fresh[m] = strip(abs(us[m]),old)
                        old *= abs(us[m])
                    for d in steps:
                        A,B = vs[d],Q**d
                        assert A*A-4*B == delta*us[d]**2 and gcd(A,B)==1
                        sample = sequence(A,B,end)
                        old = A*A-4*B
                        for n in range(2,end+1):
                            y = abs(sample[n])
                            assert sample[n]*us[d]==us[d*n]
                            new = strip(y,old)
                            old *= y
                            x = fresh[d*n]
                            # The old first-prime part divides the new one with
                            # exactly the same exponents, including below cut.
                            assert new%x==0 and gcd(x,new//x)==1
                            if d*n>=cut:
                                assert isqrt(x)**2!=x and isqrt(new)**2!=new
                                count += 1
    print('Positive lifted tests at d*n above cutoff',count)


def check_high():
    # Here Q=v^2 and the relevant odd squarefree part is that of
    # v*(|P|+2v). Most cases in this scan are not integer samples.
    count = 0
    hit = Counter()
    small = Counter()
    failures = Counter()
    for v in range(4,129,4):
        if v%16==0:
            continue
        q = v*v
        valuation = 4 if v%8 else 6
        cut = 7 if v%8 else 13
        for p in range(2*v+1,2*v+161,2):
            if gcd(v,p)!=1:
                continue
            k = kernel(v*(p+2*v))
            D = p*p-4*q
            for P in [p,-p]:
                old = D
                for n,x in enumerate(sequence(P,q,54)):
                    if n<2:
                        continue
                    fresh = strip(abs(x),old)
                    old *= abs(x)
                    fail = isqrt(fresh)**2==fresh
                    if fail:
                        failures[(valuation,n)] += 1
                    count += 1
                    if k in (1,3) and n>=cut:
                        hit[valuation] += 1
                        assert not fail,(P,q,n,k)
                        # Neither sign of the square root of Q can give
                        # a trace P from an integral two-step sample.
                        if all(isqrt(p+2*s*v)**2!=p+2*s*v for s in (-1,1)):
                            small[valuation] += 1
    print('Positive square Q tests',count,'at D0 in {1,3} above cutoff',dict(hit))
    print('Of these, no integral two-step sample for either sign of P',dict(small))
    print('Observed exceptions (v2,n) in entire positive square scan',sorted(failures.items()))


if __name__ == '__main__':
    check_negative()
    check_powers()
    check_high()
