"""Check Frobenius branch recovery in Z[X]/Phi_p, using exact coefficients."""
from math import comb
from random import Random
from sympy import Poly, symbols


def ring_test(p, M):
    # Represent elements by polynomials of degree at most p-2.
    mod = 2**M

    def reduce(a):
        return [(u-a[-1])%mod for u in a[:-1]]

    def plus(a,b):
        return [(x+y)%mod for x,y in zip(a,b)]

    def scale(a,t):
        return [x*t%mod for x in a]

    def mul(a,b):
        c = [0]*p
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[(i+j)%p] += x*y
        return reduce(c)

    def sigma(a):
        return reduce([(a+[0])[pow(2,-1,p)*j%p] for j in range(p)])

    one = [1]+[0]*(p-2)
    rng = Random(31*p+M)
    def branch(a):
        b = sigma(a)
        odd = plus(one,scale(a,2))
        eightU = plus(mul(plus(one,scale(a,4)),plus(one,scale(b,4))),
                      scale(mul(odd,odd),-1))
        assert all(i%8 == 0 for i in eightU)
        # Need U modulo 2^(M-2), since j>0 contributes a factor 4.
        twiceU = plus(plus(b,scale(mul(a,a),-1)),scale(mul(a,b),4))
        U = [i//2 for i in twiceU]
        assert scale(U,8) == eightU
        root = odd
        uj = one
        for j in range(1,M):
            uj = mul(uj,U)
            cat = comb(2*j-2,j-1)//j
            coeff = (-1)**(j-1)*2*cat*2**j
            # Expand the negative power via its finite geometric coefficients.
            part = [0]*(p-1)
            ak = one
            for k in range(M-j):
                part = plus(part,scale(ak,(-2)**k*comb(2*j-2+k,k)))
                ak = mul(ak,a)
            root = plus(root,scale(mul(part,uj),coeff))
        return root
    for _ in range(12):
        v = [rng.randrange(mod) for _ in range(p-1)]
        y = plus(one,scale(v,2))
        a = plus(v,mul(v,v))
        assert branch(a) == mul(y,sigma(y))
        c = [rng.randrange(mod) for _ in range(p-1)]
        d = [rng.randrange(mod) for _ in range(p-1)]
        assert branch(plus(plus(c,d),scale(mul(c,d),4))) == mul(branch(c),branch(d))
    return 12


def denominators():
    z = symbols("z")
    top = Poly((1-z**12)**4,z)
    for a in [2,-2,1,-1]:
        g = Poly((1+a*z+z*z)*(1+a*z**2+z**4),z)
        assert top.rem(g).is_zero
    for t in range(2,200):
      for L in (4096*t*t,4096*t*(2*t-1).bit_length()):
        for M in [L**2//32,L**2//32+1,3*L**2+2,10**100]:
            u = L*(L-1)//2
            h = (12*M+u-1)//u
            assert h*u>=12*M and h*L**2<=57*M
            assert 4*h*t*L*L.bit_length() < M
            S = t*(t+1)//2
            J = 9*M*S + 3*S
            assert 4*S*h*(L**3-L)+4*J < 300*M*S*L


if __name__ == "__main__":
    assert __debug__
    total = sum(ring_test(p,M) for p in [7,17,31,41] for M in [5,10])
    denominators()
    print("Frobenius branch and product checks",total)
    print("All four denominator shapes and 1584 size checks passed")
