"""Check the finite projection corollary using two interval lengths.
No enumeration of exponents and no sign-rank calculation. Requires SymPy.
"""
from math import gcd
from sympy import primerange


def controls(q):
    # Use the largest odd primitive root below 2q, found by direct enumeration.
    h = q//2
    g = next(r for r in range(2*q-1,0,-2)
             if r != q and len({pow(r,i,q) for i in range(q-1)}) == q-1)
    # S_g(z) from the upper-half indicator of g*z modulo 2q for 1<=z<q.
    sign = [int(g*z%(2*q)>q) for z in range(q)]
    bits = [sum(sign[x*j%q] << (x-1) for x in range(1,h+1)) for j in range(q)]

    def interval(step):
        out = [0]
        for i in range(1,h+1):
            out.append(out[-1]^bits[step*i%q])
        return out

    unit = interval(1)
    assert unit[h]==2**h-1
    for p in primerange(3,q):
        scaled = interval(p)
        possible_old = (q-(-1)**h)%(2*p)==0
        for k in range(1,p*q//2):
            r = k%q
            word = unit[min(r,q-1-r)]^scaled[k//p]
            assert not possible_old or word!=unit[h]
            if word==0:
                odd = sum(3*j//p+j//p for j in range(1,k+1) if gcd(j,p*q)==1)%2
                assert p>3 and odd
                yield p,q,k


if __name__=='__main__':
    exceptions = [x for q in primerange(7,252) for x in controls(q)]
    print("Interior zeros up to reflection, excluded by slope 3 at p:", exceptions)
    assert exceptions==[(17,29,82)]
