"""Independent character and norm checks. Python 3.10+."""
import sys
from pathlib import Path
from math import gcd,isqrt,prod
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sieve'))
from audit_bridges import audit

if not __debug__:raise SystemExit("Run with assertions")
aux=(5209,26041,31249,36457,52081,62497)
for ell in aux:audit(651,64,ell,None)
audit(615,16,44281,(5,41,11,4))
audit(663,256,15913,(13,17,15,4))

def prime(q):return q>=2 and all(q%i for i in range(2,isqrt(q)+1))
small=[i for i in range(2,49) if prime(i)]
# Each of the three conjugates is bounded by 3 times the coset size times 3.
bound=(9*60)**3
q=1+217*(2*bound//217+1)
while not prime(q):q+=217
assert q>2*bound
print("norm modulus",q)

def check(f,gen):
    units={i for i in range(f) if gcd(i,f)==1}
    cubes={i**3%f for i in units}
    subgroup={i*pow(gen,j,f)%f for i in cubes for j in range(3)}
    assert len(subgroup)*3==len(units)
    a=min(units-subgroup)
    parts=[{i*pow(a,j,f)%f for i in subgroup} for j in range(3)]
    assert set.union(*parts)==units and len(subgroup)<=60
    splits=[p for p in small if p%f in subgroup]
    target=2+2*len(splits)
    def periods(p):
        for h in range(2,p):
            root=pow(h,(p-1)//f,p)
            if len({pow(root,i,p) for i in range(f)})==f:break
        else:raise AssertionError(p)
        return [sum(pow(root,i,p) for i in part)%p for part in parts]
    P={p:periods(p) for p in (q,)+aux}
    def values(p):
        return [sum(u*P[p][(i+j)%3] for i,u in enumerate(x))%p for j in range(3)]
    squares={p:{i*i%p for i in range(1,p)} for p in aux}
    span={0}
    for x in product(range(-3,4),repeat=3):
        n=prod(values(q))%q
        n=min(n,q-n)
        assert n<=bound
        if n==0:continue
        for p in small:
            while n%p==0:n//=p
        if n!=1:continue
        v=0
        for p in aux:
            y=values(p)
            assert all(y)
            for i in range(3):v=2*v+int((y[i]*y[i-1])%p not in squares[p])
        span|={w^v for w in span}
    print("conductor",f,"generator",gen,"split",splits,"span",len(span))
    assert target==10 and len(span)==2**target
    return subgroup

check(7,1)
check(31,1)
# Two distinct mixed lines in the quotient by cubes.
mixed=[]
for g in range(2,217):
    if gcd(g,217)>1 or pow(g,2,7)==1 or pow(g,10,31)==1:continue
    if mixed and g in mixed[0]:continue
    mixed.append(check(217,g))
    if len(mixed)==2:break
assert len(mixed)==2 and mixed[0]!=mixed[1]
