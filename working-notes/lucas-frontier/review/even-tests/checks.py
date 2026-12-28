from pair import *
from itertools import product
def omega(m,c,e):
    return sum(int(mobius(m//v))*w*D(v//t,c%(v//t),e%(v//t))/(v//t) for v in divisors(m) if (m//v)%2 for t,w in zip([1,2,4,8],[2,-5,4,-1]))
def correction(m,c):
    return sum(int(mobius(m//v))*w*F(gcd(c,v//t)**2,12*(v//t)) for v in divisors(m) if (m//v)%2 for t,w in zip([1,2,4,8],[2,-5,4,-1]))
def apr(m,c):
    return -sum(A(c*j,m) for j in range(m//4+1,m//2) if gcd(j,m)==1)
for m in [24,40,56,120,48,80,96,240,168]:
 for c,e in product(range(-5,6),repeat=2):
    if gcd(c,e,m)!=1:continue
    assert omega(m,c,e)-omega(m,c,c+e)-omega(m,c+e,e)==-sum(correction(m,x) for x in (c,e,c+e)), (m,c,e)
    if c%2==0 or e%2==0:continue
    r=gcd(e,m)
    x=next(x for x in range(m) if x%r==0 and (x*(e//r)-c)%(m//r)==0)
    assert omega(m,c,e)==2*int(mobius(r))*apr(m,x),(m,c,e,x,omega(m,c,e),2*int(mobius(r))*apr(m,x))
 print(m,'passed')
