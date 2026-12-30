"""Run after audit_paired_support.py. Python 3.10+ and SymPy.
Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd
from sympy import divisors, factorint, isprime, primitive_root

# Output "misses" in audit_paired_support.py
residual = [
    55,65,77,145,203,205,209,221,253,259,287,295,299,305,319,335,355,371,
    377,385,395,407,445,473,493,497,505,551,581,583,595,611,665,667,679,
    689,695,707,715,737,745,791,799,805,815,851,895,899,901,905,935,943,
    955,973,979,985,995,1015,1027,1043,1045,1055,1073,1079,1081,1105,
    1139,1141,1169,1195]


def check(n):
    primes = factorint(n)
    assert gcd(n,6) == 1 and max(primes.values()) == 1 and len(primes) >= 2
    p, q = min(primes), max(primes)
    m = n//q
    may = (q-1) % m == 0 or (q+1) % m == 0
    xs = [i for i in range(1,n//2+1) if gcd(i,n) == 1]
    index = {x:i for i,x in enumerate(xs)}
    d = len(xs)
    rows = {}

    def reduce(a):
        while a and a.bit_length() in rows:
            a ^= rows[a.bit_length()]
        return a

    def add(a):
        b = reduce(a)
        if b:
            rows[b.bit_length()] = b

    for f in divisors(n)[1:]:
        folded = [min(i % f, -i % f) for i in xs]
        for v in range(3,f,2):
            if gcd(v,f) == 1:
                add(sum((x*v//f % 2) << j for j,x in enumerate(folded)))

    # Columns of unit signs. Incrementally refine the partition of prefixes.
    columns = [sum(((u >> i) & 1) << j for j,u in enumerate(rows.values()))
               for i in range(d)]
    labels = [0]*d
    for h in xs:
        if may and (h-1) % m and (h+1) % m:
            continue
        inverse = pow(h,-1,n)
        layer = {}
        v = 0
        for i,x in enumerate(xs):
            key = (labels[i],v)
            labels[i] = layer.setdefault(key,len(layer))
            t = index[min(inverse*x % n,-inverse*x % n)]
            v ^= columns[i] ^ columns[t]
        assert not v
        if len(layer) == d:
            break
    assert len(layer) == d, n
    if n not in residual:
        return None

    # Test every prefix against sign comparisons by two transposed methods.
    ref = sum(3*x < n for x in xs)
    allowed = set(range(d+1))
    for h in xs:
        if may and (h-1) % m and (h+1) % m:
            continue
        perm = [index[min(h*x % n, -h*x % n)] for x in xs]
        candidates = set()
        for k in allowed:
            v = ((1 << ref)-1) ^ ((1 << k)-1)
            w = v ^ sum(((v >> t) & 1) << j for j,t in enumerate(perm))
            if not any((u&w).bit_count() % 2 for u in rows.values()):
                candidates.add(k)
        # Compare cumulative vectors of signs of u and its translate.
        inverse = [0]*d
        for i,t in enumerate(perm):
            inverse[t] = i
        prefix = [0]
        for i,t in enumerate(inverse):
            col = sum((((u >> i) ^ (u >> t)) & 1) << j for j,u in enumerate(rows.values()))
            prefix.append(prefix[-1] ^ col)
        assert candidates == {k for k in allowed if prefix[k] == prefix[ref]}
        allowed = candidates
        if allowed == {ref}:
            break
    assert allowed == {ref}, (n, allowed)

    if not (n == p*q and (p%4 == 3 or q%4 == 3 or pow(p,(q-1)//2,q) == q-1)):
        return None
    odd = d//(d & -d)
    cosets = {}
    for i,x in enumerate(xs):
        j = pow(x,odd,n)
        a = min(j,n-j)
        cosets[a] = cosets.get(a,0) ^ (1 << i)
    assert all(v.bit_count() == odd for v in cosets.values())
    for row in cosets.values():
        add(row)
    if not reduce(3):
        return 0

    for ell in [4*n*i+1 for i in range(1,50) if isprime(4*n*i+1)][:4]:
        z = pow(int(primitive_root(ell)), (ell-1)//n, ell)
        assert pow(z,n,ell) == 1 and all(pow(z,n//p,ell) != 1 for p in primes)
        bits = [0] + [int(pow(1-pow(z,j,ell),(ell-1)//2,ell) != 1)
                      for j in range(1,n)]
        for f in reversed(divisors(n)[1:]):
            y = [(n//f)*x % n for x in xs]
            for v in range(3,f,2):
                if gcd(v,f) != 1:
                    continue
                row = sum((bits[x] ^ bits[v*x % n]) << i for i,x in enumerate(y))
                add(row)
                if not reduce(3):
                    return ell
    return None


if __name__ == '__main__':
    assert len(set(residual)) == 70
    supports = [n for n in range(35,1201,2) if gcd(n,6) == 1 and
                max(factorint(n).values()) == 1 and len(factorint(n)) >= 2]
    assert len(supports) == 170 and set(residual) <= set(supports)
    print("Testing all cutoffs on", len(supports), "supports.")
    results = {n:check(n) for n in supports}
    print("All prefix signatures injective up to the identified ends.")
    results = {n:results[n] for n in residual}
    print("Unique reference cutoff at", len(results), "supports.")
    print("Sign rows and cosets", [n for n,k in results.items() if k == 0])
    print("Extra finite rows", [(n,k) for n,k in results.items() if k])
    print("Total recovered", sum(k is not None for k in results.values()))
