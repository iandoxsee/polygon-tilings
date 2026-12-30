"""Check reference cancellation and the one-row matrix test using SymPy."""
from sympy import divisors, mobius, primerange, nextprime, primitive_root
from math import prod, gcd

def rank(rows):
    basis = {}
    for w in rows:
        while w and w.bit_length() in basis:
            w ^= basis[w.bit_length()]
        if w:
            basis[w.bit_length()] = w
    return len(basis)

full = total = cancellations = 0
for q in primerange(7,300):
    d=q//2
    fold=lambda t:min(t%q, -t%q)
    J=range(1,d+1)
    R=[sum(int(q<3*((i*x)%q)<2*q)<<(x-1) for x in J) for i in J]
    one=rank(R+[(1<<d)-1])==d
    all_rows=[sum(((a*x//q)%2)<<(x-1) for x in J)
              for a in range(1,2*q,2) if a!=q]
    gen=next(i for i in J if fold(pow(3,i,q))==1)==d
    assert one==(gen and rank(all_rows)==d)
    full+=one
    total+=1
    if q%4!=3:continue
    l=int(nextprime(q))
    while (l-1)%q:l=int(nextprime(l))
    z=pow(int(primitive_root(l)),(l-1)//q,l)
    for p,k,w in [(5,5,6),(5,15,3),(5,10,6),(2,14,3),(7,35,6),(7,21,6)]:
        if gcd(k,q)>1:continue
        def trace(e):
            return [2,1,-1,-2,-1,1][(6*e//w)%6]
        def H(x):
            return prod(pow(trace(e)-pow(z,e*x,l)-pow(z,-e*x,l),int(mobius(k//e)),l)
                        for e in divisors(k))%l
        left=set(J)
        while left:
            i=left.pop()
            S=[i]
            while fold(p*S[-1])!=i:
                S.append(fold(p*S[-1]))
                left.remove(S[-1])
            assert prod(H(j) for j in S)%l==1
            cancellations+=1
print('matrix equivalences, full ranks, orbit products:', total, full, cancellations)
