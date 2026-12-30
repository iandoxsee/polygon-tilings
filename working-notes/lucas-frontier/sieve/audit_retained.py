"""Finite checks for power-centers.md. Requires SymPy."""
from math import gcd
from bisect import bisect_right
from sympy import isprime, primerange, cyclotomic_poly, symbols, totient
from audit_neighbor_compression import parity

def tower():
    H,q,g=13,46489,2169
    assert isprime(q) and pow(g,H,q)==1 and g!=1
    assert all(pow(x,(q-1)//2,q)==1 for x in (3,5,7,11)) and q%8==1
    symbols_at_half=[pow(1-(2*j-1)*H,(q-1)//2,q) for j in (1,2)]
    assert symbols_at_half==[1,q-1]
    values=set()
    for i in range(1,H):
        x=pow(g,i,q)
        values.add(x*pow((1+x)**2,-1,q)%q)
    assert sorted(values)==[1907,5330,29947,33047,33307,35950]
    def rank_test(Q):
        a,b=0,1
        for j in range(1,H+1):
            if b==0:return j
            a,b=b,(b-a*Q)%q
    assert [Q for Q in range(q) if rank_test(Q)==13]==sorted(values)
    # sin(pi/228) > sin(3/228) >= 1/76 - 1/(6*76^3) > 1/80.
    assert 80*(6*76**2-1)>6*76**3 and 4*min(values)>80**2
    bad=[l for l in primerange(3,q) if pow(l,(q-1)//2,q)!=1 and
         all(not parity(L,[H,q]) for L in (l-1,l+1))]
    assert bad==[]
    print("Tower residues, symbols, detecting auxiliary primes:",sorted(values),symbols_at_half,bad)

def endpoints():
    count=0
    for M,q,b in [(25,101,1),(27,53,1),(35,71,2),(77,307,1),(105,211,1),(11,23,3)]:
        D=M*q**b
        units=[i for i in range(1,D//2+1) if gcd(i,D)==1]
        for s in range(2,M-2):
            if gcd(s*(s+1),M)>1:continue
            for z in range(M//(s+1)+1,(M-1)//s+1):
                if gcd(z,M)>1:continue
                xmax=(D-1)//max(2*z,s+2)
                for v in (s,s+1):
                    a=z*v-M
                    assert 0<abs(a)<z and gcd(abs(a),z*D)==1
                    for X in [xmax//3,xmax]:
                        w=a*pow(z,-1,D)%D
                        hits=sum(min((w*x)%D,(-w*x)%D)<=X for x in units[:bisect_right(units,X)])
                        assert hits==bisect_right(units,X//z)
                        count+=1
    assert count
    print("Two consecutive numerators, rational tests:",count)

def homogeneous():
    # Compare homogeneous factors as polynomials at every eligible retained level.
    x=symbols('x')
    rows=0
    for n in (15,30,45,60,75,135,165,225,270,315,405,450,495,525,675):
        N=n
        while N%2==0:N//=2
        for D in range(3,N+1,2):
            if N%D or any(N%p==0 and D%p for p in primerange(3,N+1)):continue
            t=n//D if n%2 else n//(2*D)
            assert int(totient(D))*t==totient(n)
            assert cyclotomic_poly(n,x)==cyclotomic_poly(D,x).subs(x,x**t if n%2 else -x**t).expand()
            rows+=1
    print("Retained cyclotomic polynomial identities:",rows)

if __name__=="__main__":
    tower()
    endpoints()
    homogeneous()

def trace_check():
    # Compute the two Ramanujan sums from their divisor expansions.
    from sympy import divisors, mobius
    def c(D,v):
        return sum(d*mobius(D//d) for d in divisors(gcd(D,v)))
    cases=0
    for H,q in [(5,11),(7,13),(9,17),(15,31),(13,46489),(25,101),(105,211)]:
        for b in (1,2,3):
            D=H*q**b
            for j in range(-10,11):
                s=1+(2*j+1)*H
                if s%q in (0,q-1):continue
                assert (c(D,1+s)+c(D,1-s)-mobius(D))%2==0
                cases+=1
    print("Dyadic trace comparisons:",cases)

if __name__=="__main__":
    trace_check()
