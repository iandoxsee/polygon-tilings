"""Small exact checks of the two necessary-condition arguments. Requires SymPy."""
from math import gcd
from sympy import factorint, divisors, cyclotomic_poly, symbols, primerange, isprime


def lucas(P, Q, n, m):
    u, v = 0, 1
    for _ in range(n):
        u, v = v, (P*v-Q*u) % m
    return u


def examples():
    for P,Q,q,H in [(61,6686,37,9), (5831,8502022,241,121), (41,622,73,9)]:
        assert all(lucas(P,Q,i,q) for i in range(1,H))
        assert not lucas(P,Q,H,q)
        assert gcd(P,Q)==1 and P*P<4*Q and Q%4==2
        print('old prime, first index, signed prime mod 8',q,H,(q*(-1)**(q//2))%8)
    assert 5831%7==0 and pow(7,120,241)==240
    assert all(pow(int(l),36,73)==1 for l in factorint(abs(P*Q*(P*P-4*Q)*(P*P-2*Q))))
    assert P*(P*P-3*Q)%5==0 and pow(5,36,73)==72
    assert lucas(P,Q,438,5)==0 and lucas(P,Q,219,5)!=0
    print('73 survives the coefficient and V2 tests but fails at 5 dividing V219')


def ratio():
    X = symbols('X')
    total = 0
    for q,b in [(7,3),(11,6),(13,3),(17,6),(31,15),(31,30)]:
        co = [int(x) for x in cyclotomic_poly(b*q,X,polys=True).all_coeffs()]
        degree = len(co)-1
        for l in primerange(3,80):
            if b*q%l==0:
                continue
            for x in range(1,l):
                if not any(pow(x,d,l)==1 and d%b for z in (q-1,q+1) for d in divisors(z)):
                    continue
                val = 0
                for c in co:
                    val = (val*x+c)%l
                assert val==pow(x,degree//2,l)
                total += 1
    print('direct cyclotomic evaluations',total)


def words():
    total = 0
    for q,a in [(37,3),(73,6),(101,5),(199,10),(449,15)]:
        assert isprime(q) and q>3*a+3
        # At level q^2 every admissible endpoint pair has this shape.
        top = (a*q-1)//2 if a%2 else a*q//2-2
        for right in range(top):
            for left in (-right,-right-1):
                if left>=0:
                    continue
                f = [0]*q
                for i in range(left,right+1):
                    if gcd(i,a)==1:
                        f[i%q] ^= 1
                assert len(set(f[1:]))==2
                endpoints = [0]*q
                for j in [left,right+1]:
                    for i in range(j,j+a):
                        if gcd(i,a)==1:
                            endpoints[i%q] ^= 1
                assert all(f[i]^f[i-a]==endpoints[i] for i in range(q))
                total += 1
    print('nonconstant words and endpoint identities',total)


if __name__=='__main__':
    examples()
    ratio()
    words()
