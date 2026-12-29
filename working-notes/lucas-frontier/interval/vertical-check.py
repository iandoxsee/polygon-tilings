"""Top fibers, the period obstruction, and the moving part of the signs."""
from math import gcd
from cross import factors


def rotate(x, k, n):
    return (x >> k) | ((x % (1 << k)) << (n-k))


def fiber(p, M, j):
    m = p*M
    return sum(int(m < 4*((j+t*M)%m) < 3*m) << t for t in range(p))


def test_period(p, m):
    M = m//p
    allbits = (1 << p)-1
    reps = [j for j in range(1,M) if gcd(j,m)==1]
    A = {j:fiber(p,M,j) for j in reps}
    for j, bits in A.items():
        positions = [t for t in range(p) if bits >> t & 1]
        assert len(positions) in (p//2, p//2+1)
        assert (min(positions)+max(positions)+(4*j+M)//(2*M))%p==0
    # Compare B(t*j)+B(j) on each whole fiber.
    count = phase = 0
    for t in range(1,m):
        if gcd(t,m)>1:
            continue
        count += 1
        step = t%p
        ok = True
        for j in reps:
            b,u = divmod(t*j,M)
            shifted = rotate(A[u], b%p,p)
            if step != 1:
                shifted = sum(((shifted >> (step*i%p)) & 1) << i for i in range(p))
            if A[j] ^ shifted not in (0,allbits):
                ok = False
                break
        assert ok == (t in (1,m-1))
        if step==1:
            phase += 1
            assert all(min((2*(t-1)*j)%m,(-2*(t-1)*j)%m)<M for j in reps)==(t==1)
    return len(reps),count,phase


def test_moving(p,f):
    # Compute the orbit differences without polynomial factorization.
    tau = 1+f//p
    words = [int(f < 4*j < 3*f) for j in range(f)]
    tests = 0
    for r in [2,3,5,7,11,13,17,19,23,29,31]:
        if r==p or pow(r,p-1,f)==1:
            continue
        words = [v ^ words[r*j%f] for j,v in enumerate(words)]
        assert any(words[j]!=words[tau*j%f] for j in range(1,f) if j%p)
        tests += 1
    return tests


if __name__ == "__main__":
    totals = [0,0,0]
    layers=moving=0
    for m in range(3,1300,2):
        for p in factors(m):
            if m%(p*p):
                continue
            layers += 1
            for k,v in enumerate(test_period(p,m)):
                totals[k] += v
            if factors(m)==[p]:
                moving += test_moving(p,m)
    print("layers",layers,"fibers, units, phase tests",totals)
    print("noninvariance after successive differences",moving)
