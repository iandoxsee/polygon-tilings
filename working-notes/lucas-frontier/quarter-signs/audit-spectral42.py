"""Independent rational checks for the two applications of §10.2.

The intervals below enclose logarithms after reduction to [1,2].
Every float is used only for output. Run with Python 3 without -O.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O")


def log_lower(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    s = sum(2*t**i/i for i in range(1, 41, 2))
    # Tail <= 2 (1/3)^41 / (41 (1-1/9)) < 10^-20
    assert Q(2, 3**41)/41*Q(9,8) < Q(1,10**20)
    return s


UNIT = 10**15


@lru_cache(None)
def log_bound(x, upper):
    x = Q(x)
    assert x > 0
    n = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**n:
        n -= 1
    l = n*log_lower(Q(2)) + log_lower(x / Q(2)**n)
    r = Q(abs(n)+1, 10**20)
    return -Q((-(l+r)*UNIT)//1, UNIT) if upper else Q(((l-r)*UNIT)//1, UNIT)


def L(x):
    return log_bound(x, False)


def U(x):
    return log_bound(x, True)


def atan_sum(d, n):
    return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(n))


pi_low = 16*atan_sum(5, 8) - 4*atan_sum(239, 3)
gamma_low = sum(Q(1,j) for j in range(1,1025)) - U(1025)
G = Q('2.414')
assert gamma_low + L(2*pi_low) > G


# A piece (l,u,b) means reciprocal frequency y=1/x in [l,u],
# order b. R is ordinary length in this coordinate.
def piece(a, b, order):
    return (1/Q(b), 1/Q(a), order)


def arch(pieces):
    # Drop all nonpositive off-diagonal terms of C for one mark.
    return sum(b*b*(u*U(u)-l*L(l)-(u-l)*(L(u-l)+G))/4 for l,u,b in pieces)


def contact(pieces, conductor, real):
    # Enumerate all aligned p-power ratios by residue order. The p-part
    # of inertia is computed in the cyclotomic field, then projected to F.
    width = pieces[0][1]/pieces[-1][0]
    cost = 0
    shifts = []
    for p in range(2, int(width)+1):
        if any(p%d == 0 for d in range(2,p)):
            continue
        r = conductor//gcd(p,conductor)
        e = p-1 if r < conductor else 1
        if real:
            assert r > 2  # projection injective on inertia
        j = p
        while j < width:
            if (j-1)%r == 0 or (real and (j+1)%r == 0):
                shifts.append((p,e,j))
                for l,u,b in pieces:
                    for v,w,a in pieces:
                        length = max(0, min(u,w/j)-max(l,v/j))
                        cost += a*b*U(p)*length/(2*e)
            j *= p
    return cost, shifts


def tent(l, u, t, cap, high=False):
    # Integral min(t/y,cap,2-t/y) dy on [l,u], t and cap rational.
    lo,hi = (U,L) if high else (L,U)
    left,right = t/(2-cap), t/cap
    v = min(u,left)
    s = 2*(v-l)-t*hi(v/l) if v > l else Q(0)
    s += cap*max(0,min(u,right)-max(l,left))
    w = max(l,right)
    if w < u:
        s += t*lo(u/w)
    return s


def nonreal():
    I = [piece('.225','.53',1),piece('.53','1.24',2),piece('1.24','1.55',1)]
    R2 = I[1][1]-I[1][0]
    R = sum((u-l)*b for l,u,b in I)
    R_sq = sum((u-l)*b*b for l,u,b in I)
    ct, shifts = contact(I,3,False)
    assert shifts == [(2,1,4),(3,2,3)]
    def M(t,high=False):
        return sum(b*tent(l,u,t,Q(1),high)/2 for l,u,b in I)
    t = Q(7,5)
    slope = ((M(Q(1))-U(2))/2+M(t)/6-R/12)/R2
    assert slope > Q('.119274')
    assert 0 < M(Q(1))-U(2) and M(Q(1),True)-L(2) < R2
    assert 0 < M(t) and M(t,True) < 3*R2
    # At p>=5 order-two triangle loss divided by R2.
    loss = (2/(1-Q(2,30)**2)+6*t/(1-Q(6,30)**2))/R2
    assert loss < 11
    # Mark norm and stability even at H=10.
    T = Q('1.35')
    assert T**3 - T**(-3) > 2 and U(T+1/T)/2 < Q('.4')
    H = 10
    half = (H*(Q(1,2)+t/6)-U(3)/2-t*U(2)/6)/2
    assert max(t*H/6,Q(H,12)+Q('.4')+U(2)/2,R/2) < half
    assert max(t/6,Q(1,12)) < (Q(1,2)+t/6)/2
    base = (Q('.4')*R+arch(I)+R_sq*U(3)/8+ct)/R2
    total = base + Q(11,2)*U(2)+2*U(3)
    assert base < Q('1.4') and total < 8
    print('D6 slope, triangle loss, base, total', *map(float,(slope,loss,base,total)))


def real():
    I = [piece(Q(3,16)/Q('1.9'), '1.9', 2)]
    l,u,_ = I[0]
    R = u-l
    ct, shifts = contact(I,15,True)
    assert shifts == [(2,1,16),(3,2,9),(5,4,5)]
    # One half of (2.4). After y=1/x the kernel is 1/(y+y').
    reflection = (2*u*U(2*u)+2*l*U(2*l)-2*(u+l)*L(u+l))/2
    net = tent(l,u,Q(1),Q(1,2))-2*U(2)
    total = (arch(I)+reflection+ct)/R + U(1125)/4 + Q(5,2)*U(2)+U(30)
    assert total < Q('5.5') and net > 0
    assert R/net < Q('10.15') and R/net/15 < Q('.6761')
    assert max(2*U(2),R) < Q('10.15')*Q('5.5')
    print('C30 net, R/net, R/(15 net), total', *map(float,(net,R/net,R/net/15,total)))


if __name__ == '__main__':
    nonreal()
    real()
