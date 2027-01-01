"""Recompute simultaneous signs, edge digits and traces in exact arithmetic.
Binary integers encode polynomials, low coefficient first."""
from fractions import Fraction

def deg(x):return x.bit_length()-1
def div(x,y):
 q=0
 while deg(x)>=deg(y):
  k=deg(x)-deg(y);x^=y<<k;q^=1<<k
 return q,x
def gcd(x,y):
 while y:x,y=y,div(x,y)[1]
 return x
def mul(x,y):
 r=0
 while x:
  t=x&-x
  r^=y<<deg(t);x^=t
 return r
class F:
 def __init__(s,a,b=1):
  g=gcd(a,b);s.n=div(a,g)[0];s.d=div(b,g)[0]
 def __add__(s,o):
  if type(o)==int:o=F(o)
  return F(mul(s.n,o.d)^mul(o.n,s.d),mul(s.d,o.d))
 __radd__=__add__
 def __mul__(s,o):return F(mul(s.n,o.n),mul(s.d,o.d))
 def __truediv__(s,o):return F(mul(s.n,o.d),mul(s.d,o.n))
 def __pow__(s,k):
  if k==0:return F(1)
  if k==1:return s
  return (s*s)**(k//2)*(s if k%2 else F(1))

# Check every interval, independently of the uniform Lean subdivision.
masks={1:[2,3,6,7,9,14,18], 2:[3,7,8,9,14,18,24]}
cuts=sorted({Fraction(j,h) for h in range(2,25) for j in range(h//2+1)})
both=0
for u,v in zip(cuts,cuts[1:]):
    t=(u+v)/2
    def fold(k):return min((k*t)%1,(-k*t)%1)
    signs=set()
    for i,L in masks.items():
        if not sum((j*t)//1 for j in L)%2:continue
        x,y=fold(i),fold(4)
        if max(x,y)<Fraction(1,6):
            signs ^= {i if x<y else 4}
        if min(x,y)>Fraction(1,6):
            signs ^= {i if x>y else 4}
        both+=bool(signs)
    assert not signs
print(len(cuts)-1,'real intervals checked, including',both,'requiring cancellation')

# Compute directly with the three directed edges. Compare with the rational certificate.
eta=[F(0),F(2)]
for _ in range(24):eta.append(eta[-1]*eta[1]+eta[-2])
A={j:F(1)/(1+eta[j]) for j in (0,1,2,4)}
b={j:q+q**2 for j,q in A.items()}
def digit(k):
    return sum(eta[1:k],F(0))/eta[k]
def total(H,e):
    h={0:F(e),1:F(H),2:F(H)+1+A[1],4:F(H)+b[1]}
    def edge(i,j):
        D=eta[j]/(eta[i]+eta[j])+b[i]+b[j]
        return h[i]**2+(h[i]+h[j])**2*D
    return sum(sum(digit(k) for k in L)*(edge(0,i)+edge(i,4)+edge(4,0))
               for i,L in masks.items())
U=total(0,0)
K=total(1,0)+U
G=total(0,1)+U
g=F(0xdd8,0x7f7f)
assert not (K+g+g**2).n
assert not (U+F(0x60a80a0,0xb970b97)).n
T=U+g*(1+A[1])
assert not (T+F(0x7f269b0,0xb970b97)).n
assert not (G+F(0x65d574c,0x15551555)).n
print('Directed edges and Artin-Schreier certificate checked')

def inverse(a,m):
    b,u,v=m,1,0
    while b:
        q,r=div(a,b)
        a,b,u,v=b,r,v,u^mul(q,v)
    assert a==1
    return div(u,m)[1]
def trace_table(H):
    M=H.d
    mod=mul(M,M)
    # Consecutive minimal-polynomial recurrence, retaining the derivative modulo M.
    f,g=1,3
    bits={}
    for d in range(4032):
        p=2*d+1
        if p%6==1 and p%7:
            derivative=(f & int('10'*(deg(mod)+1),2))>>1
            term=mul(mul(derivative,H.n),inverse(div(f,M)[1],M))
            bit=div(term,M)[1]>>(deg(M)-1)
            assert bits.setdefault(p%252,bit)==bit
        f,g=g,div((g<<1)^f,mod)[1]
    assert (f,g)==(1,3)
    return bits
T0,T1=map(trace_table,(T,G))
assert not any(T1.values())
hits={r for r,v in T0.items() if v}
print('Excluded modulo 252:',sorted(hits))
for r in [7,43,55,91]:
    before=[p for p in range(r,5040,144) if p%5 and p%7 and p%120!=31]
    after=[p for p in before if p%252 not in hits]
    print(r,'modulo 144:',len(before),'->',len(after),'remaining modulo 5040')
