"""Independent exact replay of Section 7 using polynomial resultants.

Standard Python 3.9 or newer. Run with assertions enabled.
"""
from fractions import Fraction
from functools import reduce
from math import gcd,factorial,isqrt
from operator import xor
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions required")

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def plus(a,b,scale=1):
    x = list(a)+[0]*max(0,len(b)-len(a))
    for j,y in enumerate(b):
        x[j] += scale*y
    return trim(x)

def times(a,b):
    x = [0]*(len(a)+len(b))
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            x[i+j] += c*d
    return trim(x)

def remainder(a,b):
    a = trim(a)
    while len(a)>=len(b):
        c = Fraction(a[-1],b[-1]) if b[-1]!=1 else a[-1]
        a = plus(a,[0]*(len(a)-len(b))+b,-c)
    return a

def resultant(a,b):
    """Euclidean resultant over Q via Res(a,b)=(-1)^mn lc(b)^(m-r) Res(b,a%b)."""
    if not b or not a:
        return 0
    m,n = len(a)-1,len(b)-1
    if n==0:
        return b[0]**m
    tail = remainder(a,b)
    return (-1)**(m*n)*b[-1]**(m-len(tail)+1)*resultant(b,tail)

# Characteristic polynomial from the recurrence for z^i + z^-i.
s,t = [2],[0,1]
for j in range(2,6):
    s,t = t,plus([0]+t,s,-1)
f = plus(plus(times(t,t),t,-1),[1],-1)
assert len(f)==11 and f[-1]==1
norm = lambda a: resultant(f,a)
assert norm([j*f[j] for j in range(1,11)]) == -(5**17)
assert norm([0,1]) == -1
assert norm([-1,-1]) in (-1,1) and norm([-1,1]) in (-1,1)
assert f[-2]==0 and f[1]==-5 and f[0]==-1

# A symbolic norm comparison. With C=1, U_25=U_5 f(P^2+2).
# Weighted homogeneity recovers C arbitrary. No sequence samples needed here.
u,v = [],[1]
for n in range(1,26):
    u,v = v,plus([0]+v,u)
    if n==5:
        u5=u
r = []
for c in reversed(f):
    r = plus(times(r,[2,0,1]),[c])
assert u==times(u5,r)
print("Minimal polynomial, discriminant, unit norms and symbolic atom identity passed")

# Unramified residue degrees via Frobenius on t modulo f modulo ell.
def power_mod(t,n,p):
    z = [1]
    for _ in range(n):
        z = trim([a % p for a in remainder(times(z,t),f)])
    return z
assert isqrt(5**17*factorial(10)**2)//10**10==316
norms = {5}
for p in range(2,317):
    if p==5 or any(p%d==0 for d in range(2,isqrt(p)+1)):
        continue
    # Smallest Frobenius power fixing theta recovers the common residue degree.
    r=[0,1]
    for d in range(1,11):
        r=power_mod(r,p,p)
        if r==[0,1]:
            break
    assert r==[0,1] and d==next(i for i in range(1,11) if pow(p,i,25) in (1,24))
    if p**d<=316:
        norms.add(p**d)
assert norms=={5,49,101,149,151,199,251}
generators=[[2,1],[-1,2,2],[1,-2,-2,1],[1,0,1,1],[-1,2,1],[-2,0,2,1],[-1,-1,2,1]]
assert sorted(norms)==[norm(g) for g in generators]
print("Frobenius orders and generator norms:",sorted(norms))

# Signature rank by exhausting the entire subspace. The two shorter witness
# counts use strict rational comparisons with the angles pi/3 and 2pi/3.
I = [i for i in range(25) if gcd(i,50)==1]
def negative(j):
    return {i for i in I if 25<2*(i*j%50)<75}
signs = [sum(1<<i for i,k in enumerate(I) if k in negative(j)) for j in I]
assert signs==[0x3e0,0x31c,0x0da,0x0ae,0x156,0x169,0x0b5,0x24d,0x233,0x383]
assert len({reduce(xor,x,0) for x in product(*[(0,s) for s in signs])})==1024
assert negative(1) & {i for i in I if 3*i<50} == {13}
assert negative(9) & {i for i in I if 3*i>50} == {19}
print("All 1,024 signature combinations and both short negative intersections passed")

# Exhaust every square mod 4, using that the square only depends on the lift mod 2.
for k in (1,5):
    v = [1] if k==1 else [2,1]
    squares={}
    for w in product(range(2),repeat=10):
        r=remainder(times(v,times(w,w)),f)
        r=[a%4 for a in r]+[0]*(10-len(r))
        key=tuple(a%2 for a in r)
        assert key not in squares
        squares[key]=(w,r)
    assert len(squares)==1024
    for c in range(4):
        B=[(1+2*c)%4,(-c)%4]+[0]*8
        w,r=squares[tuple(a%2 for a in B)]
        mask=sum(1<<i for i in range(10) if r[i]!=B[i])
        assert mask==({1:[0,0x1ac,2,0x1ae],5:[1,0x1af,3,0x1ad]})[k][c]
        assert (not mask)==(k==1 and c==0)
print("Both sets of 1,024 mod-four squares and all residual masks passed")

# Verify the Frobenius obstruction before any degree-ten reductions.
def coeff4(x):
    return trim([a%4 for a in x])
for P,C in product(range(1,4,2),range(4)):
    B = [P*P+2*C,-C]
    sB = [P*P,0,C]
    assert coeff4(plus(times(B,B),sB,-1))==coeff4([0,-2*C,C*(C-1)])
    assert coeff4(plus(times(times(B,B),[4,0,-1]),times(sB,[4,4,1]),-1))==coeff4([0,0,-2,2*C,-C*(C+1)])
print("Frobenius formulas passed coefficientwise")


# Direct 5-power branch. Confirm failure of the original transfer and the trace
# needed in the repaired proof for j=2 through 5, including the first bad transfer.
v0,v1=2,1
for i in range(1,5):
    v0,v1=v1,v1+2*v0
assert (v1,2**5)==(31,32)
G=[0,1]
for j in range(2,6):
    G2=times(G,G)
    G3=times(G,G2)
    G5=times(G3,G2)
    G=plus(plus(G5,G3,-5),G,5)
    F=plus(plus(times(G,G),G,-1),[1],-1)
    d=2*5**(j-1)
    assert (len(F),F[-1],F[-2],F[1],F[0])==(d+1,1,0,-5**(j-1),-1)
    assert pow(2,d,5**j)==5**j-1 and pow(2,2*d//5,5**j)!=1
print("Even-C transfer failure and replacement trace checks passed at j=2 through 5")
