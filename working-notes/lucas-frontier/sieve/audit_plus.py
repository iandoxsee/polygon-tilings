"""Exact sign, digit and trace checks for the complementary center."""
from fractions import Fraction

from audit_one_unit import mul, divmod2, Q, eq, z, one

E=[z,Q(2)]
for _ in range(15):
    E.append(E[1]*E[-1]+E[-2])

I = [1,2,3,6]
W = [[2,3,5,7,8,10,16],[4,8,12,16]]


def check_signs():
    # Breaks at j*x integer (W), (i+-j)*x integer (differences),
    # and 6*i*x integer (twist). No admissible prime meets a break.
    breaks = {Fraction(j,h) for h in [*range(1,17),18,36] for j in range(1,h//2+1)}
    breaks.add(Fraction(0))
    cuts = sorted(breaks)
    for left,right in zip(cuts,cuts[1:]):
        x = (left+right)/2
        def val(i):
            return -min(i*x % 1, -i*x % 1)
        a,b,c,f = map(val,I)
        twist = (-1)**sum(6*val(i)>-1 for i in I)
        # Only signs of roots and their difference are needed.
        r = twist*(a-b)*(f-c)
        t = twist*(a-c)*(f-b)
        s = twist*(c-b)*(f-a)
        expect = ((1,0) if min(r,t)>0 else (0,1) if s<0 else (1,1))
        bits = tuple(sum(j*x//1 for j in w)%2 for w in W)
        assert bits in ((0,0),expect)
    print('Sign intervals checked:',len(cuts)-1)


def check_digits():
    a,b,c,f = (E[i] for i in I)
    A,B,C,F = ((one+v).inv() for v in (a,b,c,f))
    S = A+B+C+F
    eq(S,Q(0xa8,0x151))
    R = (A+B)*(F+C)
    T = (A+C)*(F+B)
    du = S+S*S
    dr = du+b*(a+b).inv()+c*(f+c).inv()
    dt = du+c*(a+c).inv()+b*(f+b).inv()
    ds = du+b*(c+b).inv()+a*(f+a).inv()
    def digit(j):
        return sum(E[1:j],z)*E[j].inv()
    l,v = (sum((digit(j) for j in w),z) for w in W)
    g,h = Q(0xddd,0x1510),Q(0x13a9,0x2ec0)
    y = Q(0xf6,0x1510)
    eq(g*g+g,dr*l+(dr+ds)*v)
    eq(h*h+h,dt*l+(one+ds)*v)
    eq(y*y+S*y,(l+g)*R+(l+v+h)*T)
    print('Three identities verified in F2(u)')


def invmod(a,b):
    v,w=1,0
    while b:
        q,r=divmod2(a,b)
        a,b=b,r
        v,w=w,v^mul(w,q)
    assert a==1
    return v


def check_period():
    a,b=0xf6,0x1510
    e,f=0,2
    psi=1
    excluded=[]
    for i in range(1,73):
        psi ^= f
        p=2*i+1
        if p%3:
            derivative=(psi&0xaaaa)>>1
            rem=divmod2(mul(a,mul(invmod(psi,b),derivative)),b)[1]
            if rem>>(b.bit_length()-2):
                excluded.append(p%144)
        e,f=f,divmod2((f<<1)^e,b)[1]
    assert (e,f,psi)==(0,2,1)
    assert excluded==[5,11,13,17,19,25,29,37,41,49,65,71,73,79,95,103,107,115,119,125,127,131,133,139]
    print('Excluded modulo 144:',excluded)


if __name__=='__main__':
    check_signs()
    check_digits()
    check_period()
