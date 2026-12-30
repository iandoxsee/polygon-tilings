"""Exact finite checks for the multiplier argument. Uses SymPy."""
from itertools import combinations
from math import gcd,prod,comb
from sympy import primerange, isprime

def multipliers():
    examples=products=0
    Y=173
    for H in range(5,90):
        h=H
        while h%2==0: h//=2
        if h<5:continue
        zero=H==2*h
        rows={}
        for r in primerange(3,Y+1):
            if gcd(r,h)==1:rows.setdefault(r%h,[]).append(r)
        v=max(rows,key=lambda u:len(rows[u]))
        a=next(a for a in range(1,2*h+1) if a%2==zero and (a*v-(2 if zero else 1))%h==0)
        assert all((a*r)%h==(2 if zero else 1) and (a*r)%2==zero for r in rows[v])
        for q in primerange(1000,2000):
            if q%h not in (1,h-1):continue
            for sign in [1,q-1]:
                group=[r for r in rows[v] if pow(a*r,(q-1)//2,q)==sign]
                if len(group)<3:continue
                vals={prod(t) for t in combinations(group,3)}
                assert len(vals)==comb(len(group),3) and max(vals)<=Y**3
                assert len({pow(t,(q-1)//2,q) for t in vals})==1
                examples+=1
                products+=len(vals)
    print("Constant-character classes and products checked:",examples,products)
    assert examples and products

def zero_counts():
    cases=0
    for h,q in ((5,101),(7,139),(9,127),(15,151),(25,251)):
        assert isprime(q)
        for b in [1,2]:
            D=h*q**b
            for K in (3,7,19,40,110):
                entries=[x for x in range(1,K+1) if gcd(x,D)==1]
                for d in [0,3,6]:
                    pairs=[]
                    for s in range(h+2,q-2,2*h):
                        if 6*s*K>=D: break
                        def test(v):
                            z=[min(x*v%D,-x*v%D) for x in entries]
                            return sum((r<=K)^bool(d and d*r<D) for r in z)%2
                        pairs.append(test(s)^test(s*pow(2,-1,D)%D))
                        cases+=1
                    assert len(set(pairs))<=1
    print("Zero-end pairs checked:",cases)
    assert cases

if __name__=="__main__":
    multipliers()
    zero_counts()
