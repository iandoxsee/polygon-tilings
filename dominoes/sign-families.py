"""Run sign-blocks first. No extra packages. Requires Python 3.10+, assertions on."""
from math import gcd, isqrt, lcm
from collections import Counter
from sys import stdin, stderr

X = 2**32-1
rows = [tuple(map(int,line.split())) for line in stdin]
assert len(rows)==32 and all(m>=3 and u>1 for m,u,r in rows)

def kernel_product(a,b):
    return a*b//gcd(a,b)**2

def min_square_multiple(t):
    # Least integer j such that t | j^2.
    j = 1
    p = 2
    while p*p<=t:
        if t%p==0:
            j *= p
            t //= p
            if t%p==0:
                t //= p
        else:
            p += 1
    return j*t

def allowed(n):
    return n%7!=0 and n%30!=0

def values(start):
    return [start*j*j for j in range(1,isqrt(X//start)+1) if allowed(start*j*j)]

solutions = {}
seen = set()
def visit(pos, selected, needed, sf):
    j = min_square_multiple(needed//gcd(needed,2*sf))
    start = 2*sf*j*j
    if start<=X and allowed(start):
        assert start%needed==0
        vals = values(start)
        assert not seen.intersection(vals)
        seen.update(vals)
        solutions[start]=(selected,len(vals))
    for i in range(pos,len(rows)):
        m,u,r = rows[i]
        fixed = lcm(needed,m*u)
        if fixed<=X and allowed(fixed):
            visit(i+1,selected+[m],fixed,kernel_product(sf,r))

visit(0,[],2,1)
print("base\tcount\torders")
for n,(selected,count) in sorted(solutions.items()):
    print(n,count,",".join(map(str,selected)) or "-",sep="\t")
assert len(set(m for s,c in solutions.values() for m in s))==24
avoid = X-1-X//7-X//30+X//210
print("families",len(solutions),"sign splits",len(seen),"irreducible",avoid-len(seen),file=stderr)
print("selected sizes",sorted(Counter(len(s) for s,c in solutions.values()).items()),file=stderr)
for x in (100,1000,10**4,10**5,10**6,10**7,10**8,10**9,X):
    splits=sum(n<=x for n in seen)
    print(x,splits,x-1-x//7-x//30+x//210-splits,file=stderr)
