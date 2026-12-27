# Bounds for c7(2), c7(3), c3(1).
from fractions import Fraction as F
from itertools import product
f=lambda x:x**3-x**2-2*x+1
# roots are 2cos(j*pi/7), j=1,3,5
pairs=[(-1247,-1246),(445,446),(1801,1802)]
for a,b in pairs:assert f(F(a,1000))*f(F(b,1000))<0
bounds=[]
for (lo,hi),(a,b) in zip([(1246,1247),(445,446),(1000,1000)],[(1800,1805),(1245,1250),(1617,1619)]):
    l,r=F(a,1000),F(b,1000)
    assert l-1/l<F(lo,1000)<=F(hi,1000)<r-1/r
    bounds.append((l,r))
for i,j,k in product(range(-2,3),range(-2,3),range(-1,2)):
    if i==j==k==0:continue
    u=v=F(1)
    for e,(l,r) in zip((i,j,k),bounds):
        u*=min(l**e,r**e)
        v*=max(l**e,r**e)
    assert not u<=1<=v
print('No additional relations in exceptional class')
