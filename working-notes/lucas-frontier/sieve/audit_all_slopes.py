"""Extend the 20 residual primes of audit_sparse_steps.py to arbitrary slopes."""
from audit_sparse_steps import columns, divisor, period, test, primitive_root, ps

rare = (277,311,337,349,373,421,683,751,883,1009,1021,1051,1117,
        3067,3557,3571,4789,9181,19531,29581)
assert len(set(rare)) == 20
count = last = 0
for v in rare:
    assert v in ps and v > 251
    g = int(primitive_root(v))
    if not g%2:
        g += v
    G = divisor(v,g)
    d = G.bit_length()-1
    assert d and (v-1)//period(G,v//2) < 64
    A = columns(v,g,G)
    for r in range(1,v//2+1):
        last = max(last,test(A,r,d))
        count += 1
print('primes',len(rare),'slopes',count,'last row',last)

# For the smaller primes, enumerate two prefix masks directly when necessary.
def small(v):
    h = v//2
    g = int(primitive_root(v))
    if not g%2:
        g += v
    if divisor(v,g) == 1:
        return
    def prefix(r):
        yield 0
        value = 0
        for j in range(1,h+1):
            value |= 1 << (min(j*r%v,-j*r%v)-1)
            yield value
    signs = [sum(((g*(j*a%v)//v)&1)<<(j-1) for j in range(1,h+1))
             for a in range(1,h+1)]
    def key(mask):
        return sum(((mask & s).bit_count()&1)<<i for i,s in enumerate(signs))
    words = list(prefix(1))
    for r in range(1,h+1):
        targets = {}
        for i,f in enumerate(words):
            targets.setdefault(key(f),[]).append(i)
        for j,f in enumerate(prefix(r)):
            for i in targets.get(key(f),[]):
                if f != words[i]:
                    print('exception',v,r,i,j)
for v in ps:
    if 5 <= v <= 251:
        small(v)

# Numerical example. Trial division needs fewer than three million iterations.
from math import isqrt
p, q = 104971,7702218677849
assert all(z>1 and all(z%d for d in range(2,isqrt(z)+1)) for z in (p,q))
assert p<q and q%p not in (1,p-1) and 150*(q//(p*p)+1)<p
print('Example:',p,q,q//(p*p),q%p)

# Check every translated sine signature at the exception.
S = (1,2,3,4,5,7,10,12)
for u in range(1,58,2):
    if u==29:
        continue
    for a in range(1,15):
        assert not sum(u*(a*j%29)//29 for j in S)%2
