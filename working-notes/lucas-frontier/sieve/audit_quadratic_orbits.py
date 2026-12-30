"""Test the two conjugate factors independently in split finite fields.
Python 3.10+ and SymPy. No inference of asymptotic behavior."""
from math import gcd, prod
from sympy import (isprime, legendre_symbol, primerange,
                   primitive_root, sqrt_mod)
from test_even import trace_coeffs, homogeneous

def choose(p,delta):
    # Avoid 2, 3 and primes ramified in either field.
    for i in range(2,5000,2):
        L = i*p+1
        if L>3 and isprime(L) and legendre_symbol(delta,L)==1:
            return L, pow(int(primitive_root(L)),i,L), int(sqrt_mod(delta,L))
    raise ValueError(p)

def eval_poly(c,x,L):
    val = 0
    for a in reversed(c):
        val=(val*x+a)%L
    return val

def factors(L,z,p,basis,w,l,c):
    j=len(c)-1
    def item(i):
        z1 = w*pow(z,i,L)%L
        return pow(3,l*j,L)*eval_poly(c,(z1+pow(z1,-1,L))%L,L)%L
    return tuple(prod(item(sign*i) for i in basis)%L for sign in (1,-1))

def run():
    total=checks=0
    for p in primerange(7,170):
        if p%4!=3:continue
        H={i*i%p for i in range(1,p)}
        assert sum(H)%p==0 and len(H)==(p-1)//2
        for P,Q in [(8,3),(8,-3),(10,3)]:
            L,z,r=choose(p,P*P-4*Q)
            x=(P-r)*pow(P+r,-1,L)%L
            for s,e,f in [(5,0,1),(13,1,1),(25,2,1),(35,0,1),(5,0,2)]:
                if gcd(p,s)>1 or (f>1 and p>31): continue
                c=trace_coeffs(s)
                l=2**max(e-1,0)*p**(f-1)
                w=(-1 if e else 1)*pow(x,l,L)%L
                D,E=factors(L,z,p,H,w,l,c)
                assert (D*E)%L==homogeneous(P,Q,s*2**e*p**f)%L
                assert (E,D)==factors(L,z,p,H,pow(w,-1,L),l,c)
                total+=1
    for p in primerange(7,400):
        if p%12!=7 or legendre_symbol(13,p)!=1:continue
        # Compute J_H in each residue field at once. The two cosets can
        # give different constants at different roots. Verify Frobenius
        # by direct multiplication in the larger ring modulo X^p-1.
        for w in (3,4,9,10):
            vals=[]
            for side in (1,-1):
                coeff=[1]+[0]*(p-1)
                for i in {side*i*i%p for i in range(1,p)}:
                    coeff=[(coeff[j]-w*coeff[j-i])%13 for j in range(p)]
                assert all(coeff[i]==coeff[13*i%p] for i in range(p))
                vals.append(coeff)
            v,u=vals
            out=[sum(v[i]*u[j-i] for i in range(p))%13 for j in range(p)]
            assert len(set(out[1:]))==1 and (out[0]-out[1])%13==1
            checks+=1
    print(total,'split-field comparisons and',checks,'residue pairs modulo 13 passed')

if __name__=='__main__':
    run()
