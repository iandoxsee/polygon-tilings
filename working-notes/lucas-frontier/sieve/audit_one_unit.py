"""Polynomial and real sign checks for one-unit.md. Use Python 3.10+."""
from fractions import Fraction as F
from math import lcm

# F2[u], integer bit k gives coefficient of u^k.
def mul(a,b):
 v=0
 if a.bit_count()<b.bit_count():a,b=b,a
 while b:
  x=b&-b;v^=a<<(x.bit_length()-1);b^=x
 return v
def divmod2(a,b):
 n=b.bit_length()
 q=0
 while (k:=a.bit_length()-n)>=0:
  a^=b<<k;q^=1<<k
 return q,a
def div(a,b):
 q,r=divmod2(a,b)
 assert not r
 return q
def gcd(a,b):
 while b:a,b=b,divmod2(a,b)[1]
 return a
class Q:
 def __init__(s,a=0,b=1):
  assert b
  g=gcd(a,b);s.a=div(a,g);s.b=div(b,g)
 def __add__(s,t):return Q(mul(s.a,t.b)^mul(s.b,t.a),mul(s.b,t.b))
 def __mul__(s,t):return Q(mul(s.a,t.a),mul(s.b,t.b))
 def inv(s):return Q(s.b,s.a)
 def sq(s):return s*s
 def __repr__(s):return f'{hex(s.a)}/{hex(s.b)}'
z=Q();one=Q(1);x=Q(2)
def eq(a,b):
    assert not (a+b).a,(a,b)
u=[one]
for _ in range(18):
    u.append(u[-1]*x)
E=[z,x]
for _ in range(10):
    E.append(x*E[-1]+E[-2])
a,b,k,f=[E[i] for i in (1,5,7,11)]
R=(a+b)*(f+k)
Z=(a+k)*(f+b)
def digit(a,b):
    return b*(a+b).inv()
Ds=digit(k,b)+digit(f,a)
Dt=digit(a,k)+digit(f,b)
L=one+E[2].inv().sq()+E[6].inv().sq()
eq(R,u[16]+u[10]+u[8]+u[6])
eq(Z,u[18]+u[14])
eq(Ds,u[2]*(u[4]+u[2]+one).inv())
eq(Dt,one+u[8].inv())
eq(L,(u[8]+u[4]+one)*(u[8]+one).inv())
g=u[2]*(u[4]+one).inv()
h=(u[4]+u[2]+one)*(u[6]+u[4]).inv()
eq(L*Ds,g+g.sq())
eq(L*(one+Ds+Dt),h+h.sq())
y=(one+x).inv().sq()
eq((L+g)*R+h*Z,u[14]+u[12]+u[10]+u[2]+y+y.sq())
print('Rational identities hold over F2(u)')

# Exact order of 2cos(2 pi n x) reverses distance from n*x to Z.
# Breakpoints include all changes in ordering, sign and interval.
M=lcm(24,2,6,8,10,12,16)
def distance(x):
    return min(x%1,1-x%1)
for j in range(M//2):
    x=F(2*j+1,2*M)
    neg=(distance(2*x)<F(1,4))==(distance(6*x)<F(1,4))
    assert neg==(24*x<1 or 5<24*x<7 or 11<24*x)
    a,b,k,f=[-distance(i*x) for i in (1,5,7,11)]
    if neg:
        assert (a-k)*(f-b)<min(0,(a-b)*(f-k))
print('Real signs checked on',M//2,'open subintervals')
for p in (23,59,107):
    d=(p-1)//2
    assert all(all(n%j for j in range(2,n)) for n in (p,d))
    assert next(i for i in range(1,d) if pow(2,i,d)==1)==d-1
print('Prime examples checked')
