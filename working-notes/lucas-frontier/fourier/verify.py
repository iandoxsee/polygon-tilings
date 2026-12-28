"""Finite exact diagnostics for the step-function Fourier lemma in smooth.md.
Python 3.10+, no dependencies. A finite diagnostic gives no effective threshold.
"""
from math import prod, gcd

def polyrem(x,y):
    while x.bit_length()>=y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x

def polygcd(x,y):
    while y:
        x,y=y,polyrem(x,y)
    return x

def roots(L,primes):
    # Each x^(L/p)+1 cuts out all roots of x^L+1 of order dividing L/p.
    # Since L is odd, the polynomial x^L+1 is squarefree in F_2.
    h=(1<<L)+1
    for p in primes:
        w=polygcd(h,(1<<(L//p))+1)
        q=0
        while h:
            k=h.bit_length()-w.bit_length()
            assert k>=0
            q ^= 1<<k
            h ^= w<<k
        h=q
    return h

def logs(p,e):
    q=p**e
    d=q//p
    K={pow(a,d,q) for a in range(1,p)}
    assert len(K)==p-1
    t={};u=1
    for j in range(d):
        for a in K: t[a*u%q]=j
        u=u*(1+p)%q
    assert u==1 and len(t)==d*(p-1)
    return t

def test(D,active):
    M=prod(p**e for p,e in active.items())
    assert gcd(D,M)==1
    m=D*M
    L=prod(p**(e-1) for p,e in active.items())
    levels=[(p**e,L//(p**(e-1)),logs(p,e)) for p,e in active.items()]
    F=roots(L,active)
    bits=[0]*5
    for j in range(1,m//2+1):
        if gcd(j,m)>1:continue
        k=sum(log[j%q]*coef for q,coef,log in levels)%L
        H=4*j>m
        I=(5*j)**2<2*m*m
        row=(H,I,I^(6*j>m),I^(3*j<m),I^H)
        for a,b in enumerate(row):bits[a]^=b<<k
    return m,L,tuple(polygcd(b,F).bit_length()-1 for b in bits)

def main():
    print("m, principal order, and number of vanishing primitive Fourier coefficients")
    print("Functions H, I, I xor [1/6,1/2], I xor [0,1/3], I xor H")
    print("I is the indicator of distance to zero below sqrt(2)/5.")
    for D,pp in [(1,[3]),(5,[3]),(35,[3]),(1,[5]),(3,[5]),(9,[7]),(1,[3,5]),(7,[3,5]),(1,[3,7])]:
        print("Fixed D =",D,"active primes",pp)
        seq=[]
        for e in range(2,12):
            m=D*prod(pp)**e
            if m>300000:break
            seq.append(test(D,{p:e for p in pp}))
            print(*seq[-1])
        assert not any(seq[-1][2])
if __name__=="__main__":main()
