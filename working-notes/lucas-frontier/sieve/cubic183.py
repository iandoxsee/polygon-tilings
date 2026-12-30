"""Elementary checks for the cubic field in twelve.md."""
from fractions import Fraction as F
from itertools import product
if not __debug__: raise SystemExit('Run without -O')
H=[j for j in range(1,61) if pow(j,20,61)==1]
assert len(H)==20
c=[0]*61
for degree,coeff in enumerate((-9,-20,1,1)):
    for t in product(H,repeat=degree):
        c[sum(t)%61]+=coeff
assert len(set(c))==1

def norm(b,a,d=1):
    # Norm of (b + a*x + x^2)/d from multiplication matrix.
    u,v,w=b,9,9*(a-1)
    p,q,r=a,b+20,9+20*(a-1)
    l,m,n=1,a-1,b+20-(a-1)
    return F(u*(q*n-r*m)-v*(p*n-r*l)+w*(p*m-q*l),d**3)
assert abs(norm(-1,-4))==abs(norm(-2,-4))==1
assert all(abs(norm(b,5,d))==3 for b,d in [(0,3),(3,3),(F(3,2),F(-3,2))])
assert all(pow(j,20,61)!=1 for j in (2,5,7,13))
assert pow(11,20,61)==1

def poly(x):return x**3+x**2-20*x-9
def row(x,y):
    # Exact bounds on the quadratics over a rational bracket.
    assert x*y>0 and poly(x)*poly(y)<0
    v=[[-1,1+4*i-j,j-4*i-2,(j+5*i)/3,(j+5*i)/3+1,-2*(j+5*i)/3-1]
         for i,j in product([x,y],[x*x,y*y])]
    signs=[[int(t<0) for t in w] for w in v]
    assert all(all(w) for w in v) and all(w==signs[0] for w in signs)
    return signs[0]
rows=[row(F(i,1000),F(i+1,1000)) for i in (-4786,-445,4230)]
for x in [159,279,295]:
    assert poly(x)%367==0
    z=(x*x+5*x)*pow(3,-1,367)%367
    bits=[pow(v,183,367) for v in (-1,1+4*x-x*x,x*x-4*x-2,z,z+1,-2*z-1)]
    assert all(bits)
    rows.append([int(u!=1) for u in bits])
print('sign and character rows:',rows)
for v in product(range(2),repeat=6):
    assert not any(v) or any(sum(i*j for i,j in zip(w,v))%2 for w in rows)
print('all 63 nonempty products excluded')
