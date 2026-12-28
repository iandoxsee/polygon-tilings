"""Check the finite arithmetic in the degree-ten argument using only integers."""
from math import factorial,gcd,isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

# Coefficients are in ascending order. Arithmetic is modulo the monic f.
f=(-1,-5,25,5,-50,-1,35,0,-10,0,1)
def reduce_poly(a):
    a=list(a)+[0]*max(0,10-len(a))
    while len(a)>10:
        k=len(a)-11
        t=a.pop()
        for i in range(10):
            a[k+i]-=t*f[i]
    return tuple(a)
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return reduce_poly(c)
def norm(a):
    # Determinant of multiplication, via fraction-free elimination.
    mat=[list(reduce_poly([0]*j+list(a))) for j in range(10)]
    previous=1
    sign=1
    for k in range(9):
        pivot=next(i for i in range(k,10) if mat[i][k])
        if pivot!=k:
            mat[k],mat[pivot]=mat[pivot],mat[k]
            sign=-sign
        t=mat[k][k]
        for i in range(k+1,10):
            for j in range(k+1,10):
                v=mat[i][j]*t-mat[i][k]*mat[k][j]
                mat[i][j],r=divmod(v,previous)
                assert not r
        previous=t
    return sign*mat[9][9]

g=[0,5,0,-5,0,1]
assert mul(g,g)==reduce_poly([1,5,0,-5,0,1])
assert norm([i*f[i] for i in range(1,11)])==-5**17
bound=isqrt(factorial(10)**2*5**17)//10**10
assert bound==316
print("Discriminant 5^17, Minkowski bound rounded down",bound)
prime_norms={5}
for p in range(2,bound+1):
    if p==5 or any(p%i==0 for i in range(2,isqrt(p)+1)):
        continue
    k=next(k for k in range(1,11) if pow(p,k,25) in (1,24))
    if p**k<=bound:
        prime_norms.add(p**k)
    if p==2:
        assert k==10
generators={5:(2,1),49:(-1,2,2),101:(1,-2,-2,1),149:(1,0,1,1),
            151:(-1,2,1),199:(-2,0,2,1),251:(-1,-1,2,1)}
assert prime_norms==generators.keys()
for n,h in generators.items():
    assert norm(h)==n
print("Verified generator norms",sorted(prime_norms))

assert norm([0,1])==-1
indices=[i for i in range(1,25,2) if i%5]
rows=[]
pivots={}
for k in indices:
    # cos(pi*i*k/25) < 0 exactly for residues 13..37 modulo 50.
    v=sum(1<<j for j,i in enumerate(indices) if 13<=i*k%50<=37)
    rows.append(format(v,'03x'))
    while v:
        i=v.bit_length()
        if i not in pivots:
            pivots[i]=v
            break
        v^=pivots[i]
assert len(pivots)==10
print("Unit signs",*rows,"rank",len(pivots))
theta=(0,1)
b=(0,1,1,0,1,0,1,1)
a=mul(b,theta)
for P,C in ((1,1),(1,3),(1,2),(1,0),(0,1),(0,3)):
    target=reduce_poly([P*P+2*C,-C])
    answers=[]
    for multiplier in (1,5):
        scale=(1,) if multiplier==1 else (2,1)
        w=list(a if C%2 else (0,)) if multiplier==1 else list(b if P else (0,))
        w[0]^=P if multiplier==1 else C%2
        diff=[(x-y)%4 for x,y in zip(mul(mul(w,w),scale),target)]
        assert all(x%2==0 for x in diff)
        answers.append(sum(1<<i for i,x in enumerate(diff) if x))
    print("P parity",P,"C mod 4",C,"nonzero residual masks",*(format(x,'03x') for x in answers))
    if P==1 and C:
        assert all(answers)
    if P==1 and not C:
        assert answers[1]
    if P==0:
        assert answers[0 if C==3 else 1]
for P in range(1,41):
    for C in range(-99,100):
        if not C or P*P+4*C<=0 or gcd(P,C)!=1:
            continue
        u,v=0,1
        for i in range(25):
            u,v=v,P*v+C*u
            if i==4:
                U5=u
        assert u==U5*norm([P*P+2*C,-C])
print("Direct atom comparisons passed")
