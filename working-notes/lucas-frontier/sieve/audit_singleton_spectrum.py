"""Exact local checks. Run beside audit_sparse_steps.py with SymPy."""
from itertools import combinations
from sympy import primerange, primitive_root, Poly, cyclotomic_poly, totient, factorint
from audit_sparse_steps import divisor


def divides(a,b):
    while b.bit_length()>=a.bit_length():
        b^=a<<(b.bit_length()-a.bit_length())
    return not b


def odd(n):
    return n//(n&-n)


def exceptions():
    checked=0
    for q in primerange(5,104977):
        e=odd(q-1)
        # Above 251 the degree bound 15 uses the published computation.
        if q>251 and (e>225 or totient(e)>15):
            continue
        g=int(primitive_root(q))
        if not g%2:
            g+=q
        G=divisor(q,g)
        coeff=Poly(cyclotomic_poly(e)).all_coeffs()[::-1]
        phi=sum((int(v)%2)<<i for i,v in enumerate(coeff))
        assert not divides(phi,G),(q,e,G)
        checked+=1
    print("Cyclotomic divisibility checks beyond the degree shortcut",checked)


def mass(q,a):
    # Return the contribution in units of 1/(2-part of (q-1)/2).
    r=(q-1)//2
    r=r&-r
    t=1
    while t<=r:
        if pow(a,t,q) in (1,q-1):
            return r//t
        t*=2
    return 0


def test(q,ps):
    h=(q-1)//2
    r=h&-h
    vals=[(x*2>q) for x in range(q)]
    def shift(a):
        return [v^vals[i*a%q] for i,v in enumerate(vals)]
    total=0
    ans=[]
    for a in list(ps)+[2]:
        vals=shift(a)
        total+=mass(q,a)
        ans.append(len(set(vals[1:]))==1)
        assert ans[-1]==(total>=r),(q,ps,a)
    return ans[-2:]


def compressed_test(q):
    g=int(primitive_root(q))
    h=(q-1)//2
    e=odd(h)
    r=h//e
    powers=[pow(g,j,q) for j in range(h)]
    A=sum(int(q<4*v<3*q)<<i for i,v in enumerate(powers))
    allones=(1<<h)-1
    def diff(word,k):
        k%=h
        return word ^ ((word>>k)|((word<<(h-k))&allones))
    total=0
    factors=list(factorint(e))
    for D in range(1<<len(factors)):
        pref=1
        word=A
        for i,l in enumerate(factors):
            if D>>i&1:
                pref=diff(pref,h//l)
                word=diff(word,h//l)
        for N in range(r):
            if N or D:
                J=1<<(D.bit_count()+N.bit_count())
                assert 0<pref.bit_count()<=J and pref.bit_count()%2==0
                if q>(4*J-3)**(J//2):
                    assert word not in (0,allones)
                    total+=1
            pref=diff(pref,e)
            word=diff(word,e)
    return total


if __name__=="__main__":
    exceptions()
    total=0
    for q in primerange(5,42):
        primes=list(primerange(3,q))
        for k in range(1,len(primes)+1):
            for ps in combinations(primes,k):
                test(q,ps)
                total+=1
    assert test(17,[3,5,7,13])==[False,True]
    assert test(17,[3,5,7,11,13])==[True,True]
    print("Subsets tested directly through 41",total)
    print("Compressed lists under (3)",sum(compressed_test(q) for q in primerange(5,5001)))