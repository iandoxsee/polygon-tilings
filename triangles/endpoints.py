"""Rational checks for the endpoint lemmas. Standard Python, assertions enabled."""
from fractions import Fraction as F
from math import comb
if not __debug__:raise RuntimeError('Assertions required')
# Isolate the roots of g(x)=x^5-x^4+x^3-x+1 in disks of radius 1/10000.
def mul(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,a*d+b*c)
def norm2(z):return sum(t*t for t in z)
centers=[(F(a,10000),F(b,10000)) for a,b in
         [(-8899,0),(1589,11509),(1589,-11509),(7861,4633),(7861,-4633)]]
rad=F(1,10000)
g=[1,-1,0,1,-1,1]
for i,z in enumerate(centers):
    for w in centers[:i]:
        assert norm2([a-b for a,b in zip(z,w)])>(F('0.8')+2*rad)**2
    powers=[(1,0)]
    for _ in range(5):powers.append(mul(powers[-1],z))
    # Bound highest terms by the 1-norm, lower-bound linear coefficient by
    # a rational grid decimal, and compare squared norms for exactness.
    coeff=[tuple(sum(g[j]*comb(j,k)*powers[j-k][u] for j in range(k,6))
                 for u in range(2)) for k in range(6)]
    lower=F(int(float(norm2(coeff[1]))**0.5*1000)-1,1000)
    assert lower>0 and lower**2<norm2(coeff[1])
    slack=lower*rad-sum((abs(a)+abs(b))*rad**k for k,(a,b) in enumerate(coeff) if k>=2)
    assert slack>0 and norm2(coeff[0])<slack**2
    if i in (1,2):
        assert (F('1.16')+rad)**2<norm2(z)<(F('1.17')-rad)**2
        assert abs(z[1])-rad>F('1.15')
    else:
        assert norm2(z)<(F('0.92')-rad)**2
print('Five disjoint root disks certified.')
assert (F('1.16')**3*F('1.15'))/F('2.4')**4 > F('0.05')
assert F('0.92')**3*F('1.92')/F('0.8')**4 < 4
assert F('300')*F('0.8')**41 < F('0.04')
assert F('1.16')*F('0.96')>F('1.04')
# Endpoint at bounded distance from the right.
a=[1,0,-1,-1,1]
while len(a)<102:
    a.append(a[-1]-a[-2]+a[-4]-a[-5])
pairs=[(a[i],a[i+1]) for i in range(1,101) if i not in (4,5)]
assert all(u or v for u,v in pairs)
assert len({min((u,v),(-u,-v)) for u,v in pairs})==len(pairs)
assert max(abs(a[i+1])+F('1.2')*abs(a[i]) for i in range(1,41))<500
assert F('0.096')*F('1.16')**100>500
print('Right-end rows through index 100 certified.')
# Endpoint at bounded distance from the left.
X=[(1,0,0,0,0)]
while len(X)<101:
    a,b,c,d,e=X[-1]
    X.append((-e,a+e,b-e,c,d+e))
for i in range(2):
    X.append(tuple(x-y if i==0 else x+y for x,y in zip(X[1],X[3+3*i])))
X.append(tuple(x-y for x,y in zip(X[-2],X[0])))
def quotient(v):
    L=(0,1,-1,-1,1)
    return tuple(a-v[4]*b for a,b in zip(v,L))
P=[quotient(v) for v in X]
assert all(any(v) for v in P)
assert len({min(v,tuple(-x for x in v)) for v in P})==len(P)
assert F('0.85')*(1-F('0.87'))*(1-F('0.87')**2)>F('0.025')
assert F('1.13')*(1+F('1.13'))*(1+F('1.13')**2)<6
assert F('0.1')*F('1.12')**100>4*6/F('0.025')+4
print('Left-end rows through index 100 certified.')
