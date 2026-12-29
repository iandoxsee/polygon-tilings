"""Exact threshold comparison and small-direction checks for towerupper.md."""
from itertools import product
from math import gcd, isqrt
from sympy import factorint, primitive_root, totient, mobius


def stats(q):
    h = q//2
    f = int(totient(2*h))
    A = 2**(len(factorint(2*h))-1)
    B = 1+(4*A+1)*(isqrt(h-1)+1)
    w = 1
    while pow(2,q-1,q**(w+1))==1:
        w += 1
    # Compute (2B f + 2h sqrt(f))^f as a+b sqrt(f), no floating point.
    a,b = 1,0
    for _ in range(f):
        a,b = 2*B*f*a + 2*h*f*b, 2*h*a + 2*B*f*b
    def beats(L):
        z = L*f**f-a
        return z>0 and z*z>f*b*b
    L = 1
    new = 2*w
    while not beats(L):
        L *= q
        new += 1
    assert not beats(L//q)
    old = 2*w
    while q**(2*(old-w))*f**f <= (h*q**w)**(2*f):
        old += 1
    return h,f,A,B,w,new,old


def check(q):
    h,f,A,B,w,j,_ = stats(q)
    L = q**(j-2*w)
    # Teichmuller lift by successive q powers.
    z = pow(int(primitive_root(q)),L,L)
    assert pow(z,h,L)==L-1 and len({pow(z,i,q) for i in range(2*h)})==2*h
    directions=[pow(z,-i,L) for i in range(h)]
    def trace(i):
        n = 2*h//gcd(i,2*h)
        return int(mobius(n))*f//int(totient(n))
    for u in range(h):
        assert sum(abs(trace(v-u)) for v in range(h))==A*f
        assert all(2*abs(trace(v-u))<=f for v in range(h) if v!=u)
    # Check isolation exhaustively for a chosen extreme subset at each u.
    # Use the imaginary part after rotation by alpha_u^{-1}.
    tested=0
    shifts=[]
    for u in range(h):
        center=sum(directions[:u])
        slots={k*directions[u]%L:k for k in range(-B,B+1)}
        for bits in product((0,1),repeat=h-1):
            masked=bits[:u]+(0,)+bits[u:]
            residue=(sum(x*y for x,y in zip(masked,directions))-center)%L
            if residue in slots:
                assert slots[residue]==0 and masked==(1,)*u+(0,)*(h-u)
            tested+=1
        shifts += [(u,k*directions[u]%L) for k in range(-B,B+1) if abs(k)>4*A]
    # Rule out coincidences between far-apart slots even allowing any
    # difference of two position differences, including unused directions.
    targets = {(x-y)%L for u,x in shifts for v,y in shifts if u!=v}
    for coeff in product(range(-2,3),repeat=h):
        assert sum(x*y for x,y in zip(coeff,directions))%L not in targets
    print(q, "extreme subsets checked",tested, "four-position differences",5**h)


if __name__ == "__main__":
    for q in (5,7,11,13,17):
        check(q)
    print("prime, w, new cutoff, previous cutoff")
    for q in (5,7,11,13,17,31,43,73,127,257,509,1093):
        h,f,A,B,w,new,old=stats(q)
        print(q,w,new,old)


def square(q):
    from sympy import isprime,n_order
    P = q//2
    assert isprime(q) and isprime(P)
    assert n_order(2,P)==P-1 and gcd(n_order(2,q),P-1)==1 and q>9**3
    m = q*q
    g = int(primitive_root(m))
    if g%2==0:
        g += m
    n = q*P
    data = bytearray((n+7)//8)
    y = 1
    for i in range(n):
        floor,y = divmod(g*y,m)
        data[i//8] |= (floor%2) << (i%8)
    assert y == m-1
    a,b = sum(1<<(i*P) for i in range(q)),int.from_bytes(data,"little")
    while b:
        while a.bit_length()>=b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    deficiency = a.bit_length()-1
    assert deficiency <= q-1
    print(q,"square deficiency",deficiency,"upper bound",q-1)


if __name__ == "__main__":
    square(839)
