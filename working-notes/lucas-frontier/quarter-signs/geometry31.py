"""Compute allowed cuts without P or Q. Use python3 geometry31.py 679 903."""
from fractions import Fraction
from math import gcd
from collections import defaultdict
from sys import argv

from sympy import divisors, factorint, jacobi_symbol, mobius

def corrections(n):
    yield 1,1
    for p,e in factorint(n).items():
        m = n // p**e
        if (p-1)%m == 0 or (p+1)%m == 0:
            yield p,m

def W(n):
    a = b = 1
    for d in divisors(n):
        v = abs(1-(-2)**d)
        mu = mobius(n//d)
        if mu == 1:
            a *= v
        if mu == -1:
            b *= v
    assert not a%b
    return a//b

def tracepower(x,i,p):
    if not i:
        return 2%p
    y = tracepower(x,i//2,p)
    if i%2:
        if i == 1:
            return x
        z = tracepower(x,i//2+1,p)
        return (y*z-x)%p
    return (y*y-2)%p

def local(p,m,rlist):
    if p <= 2:
        yield 0
        return
    for x in range(p):
        if tracepower(x,m,p) != 2:
            continue
        if any(tracepower(x,m//d,p)==2 for d in factorint(m)):
            continue
        # U(r) = 1 + sum_{i=1}^{(r-1)/2} (lambda^i + lambda^(-i)).
        a,b = 2,x
        val = 1
        signs = 0
        at = 0
        for i,r in enumerate(rlist):
            while at < (r-1)//2:
                val = (val+b)%p
                a,b = b,(x*b-a)%p
                at += 1
            assert val%p
            if pow(val,(p-1)//2,p) != 1:
                signs |= 1<<i
        yield signs

def cuts(n):
    assert n > 30
    labels = [a for a in range(1,(n+1)//2) if gcd(a,n)==1]
    rlist = [1+24*i for i in range(n//gcd(n,12)) if gcd(1+24*i,n)==1]
    rows = defaultdict(set)
    refs = dict(positive=0, negative=0, third=0, sixth=0, dyadic=0)
    w = W(n)
    for i,r in enumerate(rlist):
        # The integer division by 3 must precede reduction modulo w.
        u = (pow(-2,(1-r)//2,w)*((1+2**r)//3))%w
        j = int(jacobi_symbol(u,w))
        assert j
        if j < 0:
            refs['dyadic'] |= 1<<i
    sig = [0]
    for a in labels:
        bits = sum(((a*r//n)%2)<<i for i,r in enumerate(rlist))
        sig.append(sig[-1]^bits)
        refs['negative'] ^= bits
        if 3*a<n:
            refs['third'] ^= bits
        if 6*a>n:
            refs['sixth'] ^= bits
    inv = defaultdict(list)
    for i,s in enumerate(sig):
        inv[s].append(i)
    for p,m in corrections(n):
        for ell in local(p,m,rlist):
            for name,ref in refs.items():
                if p==2:
                    possible = ('positive','negative') if m==1 else ('third','sixth')
                    if name not in possible:
                        continue
                rows[name,p].update(inv[ell^ref])
    pts = [Fraction(0)] + [Fraction(a,n) for a in labels] + [Fraction(1,2)]
    return pts,rows

def show(n):
    pts,rows = cuts(n)
    overall = set().union(*rows.values())
    measure = sum((pts[i+1]-pts[i] for i in overall),Fraction(0))
    print(n,len(overall),'of',len(pts)-1,'cuts, relative angular length',2*measure)
    if len(overall)<40:
        print('Intervals in units of 1/(2n)',[(int(2*n*pts[i]),int(2*n*pts[i+1])) for i in sorted(overall)])
    for key,sel in rows.items():
        print(' ',key,len(sel),'cuts')

if __name__=='__main__':
    for arg in argv[1:]:
        show(int(arg))
