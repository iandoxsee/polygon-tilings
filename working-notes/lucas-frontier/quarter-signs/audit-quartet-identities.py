"""Verify descent identities as rational functions in characteristic two."""
from sympy import Symbol, Poly, together

x = Symbol("x")
def zero(y):
    num, den = together(y).as_numer_denom()
    assert not Poly(den, x, modulus=2).is_zero
    return Poly(num, x, modulus=2).is_zero

def kt(a,b,c,e):
    r,t=(a+c)*(b+e),(a+e)*(b+c)
    dr=c/(a+c)+e/(b+e)
    dt=e/(a+e)+c/(b+c)
    ds=b/(a+b)+e/(c+e)
    assert zero(r*dr+(r+t)*ds) and zero(r*(1+dr)+t*(1+dt))
    return r,t,dr,dt,ds

eta=lambda j:x**j+x**(-j)
r,t,dr,dt,ds=kt(*(eta(h) for h in (13,11,3,1)))
i,w=eta(12)+eta(4),eta(4)
j=i+eta(8)
assert zero(i*i+i+r) and zero(j*j+j+t)
assert zero(i*dr+j*dt+w+1+1/(1+w))
assert zero(i*(1+dr)+(i+j)*(1+ds)+eta(12)+eta(8)+1/(1+w)+1/(1+w*w))
print("Deep identities passed")

a,b,c,e=x,x**2,x**4,x**8
r,t,dr,dt,ds=kt(a,b,c,e)
v=a+c
i=(a+c)/(1+v)+a+b
j=(a+e)/(1+v)+a+b+c
assert zero(i*i+i+r/(1+v)**2) and zero(j*j+j+t/(1+v)**2)
F=lambda j,u:sum(u**(2**k) for k in range(j))/(1+u**(2**j-1))
assert zero(i*dr+j*dt+F(2,a)+F(3,a)+F(1,b)+F(2,b))
assert not zero(F(1,b)+1)
assert zero(F(1,b)+1+b/(b+c))
u=eta(1)
assert zero(F(2,u)+1/(1+x)+1/(1+x**5))
tail=F(3,u)+1/(1+x**3)+1/(1+x**9)
assert not zero(tail)
assert zero(tail+1/(1+u**7))
for h,k in [(1,5),(2,10),(3,9)]:
    z,y=eta((k-h)//2),eta((h+k)//2)
    assert zero(1/(1+x**h)+1/(1+x**k)+z/(z+y))
print("Shallow identities passed with both correction terms")
