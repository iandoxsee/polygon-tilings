"""Exact real intervals, binary identities, and short trace table for cycle.md."""
from fractions import Fraction as F
from audit_one_unit import Q, eq, one, z
from audit_paired import series

J = [2,4,10,12]
I = [1,2,4,8]
edges = list(zip(I,I[1:]+I[:1]))


def signs():
    denoms = J+[6*i for i in I]+[n for i,j in edges for n in (i+j,abs(i-j))]
    cuts = sorted(set(F(k,n) for n in denoms for k in range(n//2+1)))
    for a,b in zip(cuts,cuts[1:]):
        t = (a+b)/2
        if sum(j*t//1 for j in J)%2:
            # Ordering within each side of the pole reverses folded distance.
            # Entries on the positive side exceed all negative entries.
            def key(i):
                d = min(i*t%1,-i*t%1)
                return (6*d>1,-d)
            bits = [key(i)>key(j) for i,j in edges]
            assert bits == [bits[0],not bits[0]]*2
    print(len(cuts)-1,'intervals checked')


def digits():
    x = Q(2)
    E = [z,x]
    for _ in range(11):
        E.append(x*E[-1]+E[-2])
    A = {i:(one+E[i]).inv() for i in I}
    H = {i:sum((A[k] for k in I if k<i),z) for i in I}
    W = sum((sum(E[1:j],z)*E[j].inv() for j in J),z)
    V = z
    for i,j in edges:
        C = A[i]+A[j]
        D = E[j]*(E[i]+E[j]).inv()+C+C.sq()
        V += H[i].sq()+C+(H[i]+H[j]).sq()*D
    powers = [one]
    for _ in range(24):
        powers.append(powers[-1]*A[1])
    eq(W*V,sum((powers[j] for j in [5,12,18,22,24]),z))
    print('Rational function identity checked')


def residues():
    selected = []
    for i in range(1,48,2):
        if i%3 and sum(series(i)>>j&1 for j in (5,9,11))%2:
            selected.append(i)
    assert selected==[11,13,17,19,29,31,35,37]
    print('Residues:',selected)


if __name__=='__main__':
    signs()
    digits()
    residues()



def arithmetic():
    plus = {5,11,13,17,19,25,29,37,41,49,65,71}
    cycle = {11,13,17,19}
    leftover = set()
    for p in range(1,144,2):
        if not p%3:
            continue
        d = p//2
        even = (d+1)//2
        third = d-p//3
        a = ((even+third)%2==0 and p%4==1)
        b = ((d+third)%2==0)
        assert a == (p%24 in (1,5))
        assert b == (p%6==1)
        if min(p,144-p) not in plus and min(p%48,(-p)%48) not in cycle:
            if (a or b) and p%8!=1:
                leftover.add(p)
    assert leftover == {7,43,53,55,91,101}
    print('Remaining modulo 144:',sorted(leftover))


if __name__=='__main__':
    arithmetic()
