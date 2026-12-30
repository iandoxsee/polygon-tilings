"""Examples and an independent test computing the trace as a sum of lifts.
Ian Doxsee used Astra 6.3 extensively. Run with Python 3 and SymPy."""
from sympy import isprime, n_order, primitive_root, factorint
from math import gcd

def check(m,q):
    factors=factorint(m)
    assert all(e==1 and p!=q for p,e in factors.items())
    assert q%24==17 and isprime(q)
    f=int(n_order(2,q))
    if f%2==0:f//=2
    h=(q-1)//(2*f)
    b=h&-h
    # The index in the order-b quotient is the largest power of two
    # dividing b for which the residue is that power modulo q.
    weight=0
    for p in factors:
        if p==3:continue
        w=1
        while w<b and pow(int(p),(q-1)//(2*w),q)==1:w*=2
        weight+=w
    assert b>1+weight
    return b

def rem(x,y):
    while x.bit_length()>=y.bit_length():
        x^=y<<(x.bit_length()-y.bit_length())
    return x

def trace_sum(m,q):
    # Sum T directly at the individual lifts in F2[X]/Phi_N.
    # Use polynomial inversion by extended Euclid.
    from sympy import cyclotomic_poly, Symbol
    n=m*q
    b=check(m,q)
    a=int(primitive_root(q))
    x=Symbol('x')
    modulus=sum(1<<i for i,c in enumerate(cyclotomic_poly(n,x,polys=True).all_coeffs()[::-1]) if int(c)%2)
    def inverse(t):
        u,v=modulus,t
        i,j=0,1
        while v:
            d=u.bit_length()-v.bit_length()
            if d<0:u,v,i,j,d=v,u,j,i,-d
            u^=v<<d
            i^=j<<d
        assert u==1
        return rem(i,modulus)
    ix={pow(a,j,q):j%b for j in range(q-1)}
    sums=[0]*b
    for y in range(1,n//2+1):
        if gcd(y,n)==1:
            sums[ix[y%q]]^=inverse(1^(1<<y)^(1<<(n-y)))
    assert len(set(sums))>1
    print("nonconstant lift sum at",n, "degree",b)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    for m,q in [(131,113),(3,17),(5,113),(15,113),(35,257),(385,1217),(5005,1217)]:
        print(m,q,check(m,q))
        if m*q<=2000:trace_sum(m,q)
