"""All local tests and the initial projected rank. Keep assertions enabled."""
from pathlib import Path
from runpy import run_path
from math import gcd
from sympy import factorint, cyclotomic_poly, symbols

# N, order h, second coset k. Use the h-subgroup of doubling except at 703.
direct=[(741,3,16),(763,3,12),(777,3,16),(793,3,74),(813,3,10),
        (815,3,6),(897,3,16),(905,3,139),(995,3,59)]
bridge=[(689,13,12),(703,3,132),(745,37,11),(831,23,2),(901,13,2),
        (915,5,14),(921,17,2),(949,3,105)]

def data(n,h,k):
    U=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    fold=lambda a:min(a%n,-a%n)
    def group(t):return list(dict.fromkeys(fold(pow(t,j,n)) for j in range(len(U))))
    D=group(2)
    g=248 if n==703 else D[len(D)//h]
    H=group(g)
    assert len(H)==h and k not in H
    J=H if (n,h,k) in bridge else sorted({fold(i*j) for i in H for j in group(k)})
    assert len(J)%2
    for p in factorint(n):
        m=n//p
        assert {a%m for a in J}<={s*pow(p,j,m)%m for s in (1,-1) for j in range(len(U))}
    if J==H:
        q=max(factorint(n))
        m=n//q
        assert q%m not in (1,m-1) or k%m in (1,m-1)
        for t in [0,sum(3*i<n for i in U),sum(6*i<n for i in U)]:
            for i in range(len(U)+1):
                A=set(U[min(t,i):max(t,i)])
                if {fold(g*j) for j in A}==A:assert not A or len(A)==len(U)
    return U,D,H,J

def check(n,h,k):
    U,D,H,J=data(n,h,k)
    mod=sum((int(a)%2)<<i for i,a in enumerate(reversed(cyclotomic_poly(n,symbols('x'),polys=True).all_coeffs())))
    piv={}
    for i in U:
        z=0
        for a in J[1:]:
            for t in range(1,n,2):z^=1<<(i*a*a*t%n)
        while z.bit_length()>=mod.bit_length():z^=mod<<(z.bit_length()-mod.bit_length())
        while z and z.bit_length() in piv:z^=piv[z.bit_length()]
        if z:piv[z.bit_length()]=z
    assert len(piv)==len(U)-len(U)//len(J)
    run=run_path(str(Path(__file__).with_name('closed-orbit.py')))['run']
    result=[run(n,h,k,c,generator=H[1]) for c in (None,2,-2,1,-1)]
    print(n,h,k,H[1],len(J),len(piv),*result,flush=True)
if __name__=='__main__':
    assert __debug__
    for row in sorted(direct+bridge):check(*row)
