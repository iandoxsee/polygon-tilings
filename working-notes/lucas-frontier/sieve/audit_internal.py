"""Run without -O. Requires Python 3.10+, SymPy and audit_twin_norm.py.
Ian Doxsee used Astra 6.3 extensively.
"""
from math import gcd, prod, isqrt
from sympy import factorint, divisors, cyclotomic_poly, Poly, symbols
from audit_twin_norm import kernel, term

def small(N):
    f = factorint(N)
    q = max(f)
    M = N // q**f[q]
    d = prod(p for p in f if f[p] > 1)
    G = [j for j in range(1,N//2+1) if gcd(j,N)==1]
    J = [j for j in range(1,N) if (j-1)%M==0 and gcd(j,N)==1]
    def fold(a):
        return min(a%N,-a%N)
    def E(V,a):
        return sum(V[fold(a+i*(N//d))] for i in range(d) if gcd(i,d)==1)%2
    for i in range(1,len(G)):
        V = {a:int(a<=G[i-1]) for a in G}
        assert any(E(V,a)!=E(V,a*h*h) for h in J for a in G)
    X = symbols("X")
    P = Poly(cyclotomic_poly(N,X),X,modulus=2)
    def value(h,mode):
        h %= N
        g = X**h+X**(N-h)
        # Direct inversion at primitive roots in characteristic two.
        ans = Poly(g,X,modulus=2)%P
        if mode:
            for s in divisors(d):
                r = h*s%N
                den = 1+X**r if mode==1 else X**r+X**(N-r)
                ans += Poly(den,X,modulus=2).invert(P)
        return ans%P
    witnesses = [next(h for h in J if value(h*h,k)!=value(1,k)) for k in range(3)]
    assert len(set(witnesses)) == 1
    print(N,len(G)-1,witnesses)

def check():
    count = [0,0,0]
    returns = 0
    for c in range(-99,100,2):
        Q = 4*c
        s = 1 if c%4==1 else -1
        for P in range(1,46,2):
            if gcd(P,c)!=1:
                continue
            delta = P*P-4*Q
            D,D2 = kernel(abs(c)),kernel(abs(c*delta))
            for N in range(9,352,2):
                if N%(D if c>0 else D2):
                    continue
                n = N if s==1 else 2*N
                group = 0 if Q<0 else (1 if delta>0 else 2)
                count[group]+=1
                new = abs(term(P,Q,n))
                f = factorint(n)
                q = max(f)
                m = n//q**f[q]
                returns += int(term(P,Q,m)%q==0 and all(term(P,Q,m//r)%q for r in factorint(m)))
                for old in [abs(delta)] + [abs(term(P,Q,n//p)) for p in f]:
                    while (g:=gcd(old,new))>1:
                        new//=g
                        old=g
                assert isqrt(new)**2 != new,(P,Q,n)
    print('negative Q, positive Q real, nonreal',count,'return ranks',returns)

if __name__ == '__main__':
    for n in [9,15,21,35,99,105,117,153]:
        small(n)
    assert term(1,4,9)==-171
    assert all(term(1,4,j)%19 for j in range(1,9))
    check()
