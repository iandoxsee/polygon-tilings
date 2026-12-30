"""Finite checks for unbounded.md. Run Python 3.10+ without optimization.

The small-prime computations test the sine identity and its consequent
one-layer restrictions. The checks on H test the arithmetic constructions
independently of any Lucas input. No finite check proves the theorem.
"""
from math import gcd, isqrt, lcm


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


SMALL = [p for p in range(2, 166) if prime(p)]


def sine_examples(e):
    tests = slopes = survivors = divisible = 0
    for p in (5, 7, 11, 13, 17):
        for q in range(p+2, 202, 2):
            if not prime(q) or q % p in (1, p-1):
                continue
            for K in range(e*p, q, e*p):
                H = q//K
                S = [x for x in range(1, K, e) if x%p]
                L = K//(e*p)
                for b in range(H+1, 2*H):
                    slopes += 1
                    divisible += (b % p == 0)
                    parities = {}
                    for j in range(1, 2*p+1):
                        u = j*q+b
                        if gcd(u, 2*p*q) != 1 or j%p == 0:
                            continue
                        a = -pow(j, -1, p) % p
                        orig = sum(u*x//(p*q) for x in S)
                        base = sum(j*x//p for x in S)
                        patch = sum(x%p == a and b*x>q for x in S)
                        assert base == (len(S)//2)*(j*e*L-1)
                        assert orig == base + patch
                        parities[a] = patch%2
                        tests += 1
                    assert set(parities) == {a for a in range(1,p) if (a*b-q)%p}
                    if len(set(parities.values())) > 1:
                        continue
                    survivors += 1
                    # Directly count all positions before removing p-multiples.
                    length = sum(b*x>q for x in range(1,K,e))
                    B, resid = divmod(length,p)
                    if e == 1:
                        assert resid in (0, 1, p-2, p-1)
                    else:
                        assert resid in (0, 1, p-1)
                    if resid > p//2:
                        B += 1
                    A = e*b*(L-B)
                    delta = q-p*A
                    assert abs(delta) < 2*e*b
                    if abs(delta)>b:
                        assert (delta-(b if delta>0 else -b)) % p == 0
    assert divisible and survivors
    return tests, slopes, divisible, survivors


def dyadic_multiple(s, cap):
    assert 0 < s <= cap
    v = s << ((cap//s).bit_length()-1)
    assert v <= cap < 2*v
    return v


def lift(H,s):
    n = dyadic_multiple(s,H//4)
    # h = 2n times the nearest integer to 3H/(4n).
    h = 2*n*((3*H+2*n)//(4*n))
    assert 5*H<=4*h<=7*H and h%2==0
    return h


def graph(H):
    base = lift(H,1)
    D = dyadic_multiple(1,H//64)
    for b in ((H//D+1)*D,(H//D+2)*D):
        assert H<b and 1000*b<=1032*H and gcd(base,b)>=D
    edges = 0
    for ell in SMALL:
        for t in (1,2,3,5,7,11,15,30):
            if 4*ell*t>H:
                continue
            s = dyadic_multiple(ell*t,H//4)
            for x in {s,ell*t}:
                h, other = lift(H,x), lift(H,x//ell)
                common = gcd(h,other)
                assert common*8*ell>H
                assert common*20000>14*H
                edges += 1
    return edges


def valid_g(H,g):
    assert g%2==0 and g%3!=0 and 63*H<100*g<87*H
    v=g
    for ell in SMALL:
        if v==1:
            break
        if v%ell==0:
            f=1
            while v%ell==0:
                v//=ell
                f*=ell
            assert 4*f<=H
    assert v==1


def chain(H):
    if H<768:
        for g in (500,520):
            valid_g(H,g)
        assert 61*1032*H<10*1000*20000
        return 0
    Gstar=dyadic_multiple(1,H//96)
    assert Gstar>=8
    kstar=next(k for k in range(61,134) if gcd(k,30)==1 and
               630*H<1000*k*Gstar<696*H)
    gstar=kstar*Gstar
    valid_g(H,gstar)
    valid_g(H,5*gstar//4)
    v=1
    previous=gstar
    first=None
    while 180*v<=H:
        G=dyadic_multiple(v,H//45)
        assert G%4==0 and G*90>H
        choices=[k for k in range(29,79) if gcd(k,30)==1 and
                 63*H<100*k*G<87*H]
        i,j=choices[:2]
        assert gcd(i,j)==1 and i*j>=29*31
        g=i*G
        alt=j*G
        valid_g(H,g)
        valid_g(H,alt)
        assert g+alt<310*gcd(g,alt)
        if first is None:
            first=(g,alt)
            assert G%Gstar==0
            assert gstar+g<310*gcd(gstar,g)
        else:
            assert 5*last in (4*G,8*G)
            bridge=next(5*last*k for k in range(1,17) if k%3 and
                        63*H<100*5*last*k<87*H)
            valid_g(H,bridge)
            for endpoint in (previous,g):
                assert endpoint+bridge<310*gcd(endpoint,bridge)
        previous,last=g,G
        v*=5
    assert v//5*900>H
    assert 200*lcm(*first,previous)>H*H
    return 1


if __name__ == "__main__":
    for e in (1,2):
        print("e =",e,"sine lifts, slopes, p|b, uniform patches:",*sine_examples(e))
    sizes=set(range(666,20001))
    for base,scale in ((2,96),(2,45),(5,180)):
        for j in (8,12,17,31,60,120,256,512):
            sizes.update(scale*base**j+delta for delta in (-1,0,1))
    sizes.update((10**30+31,10**90-1,10**201+19))
    ordinary=sum(map(chain,sorted(sizes)))
    print("H values, small case, regular case:",len(sizes),len(sizes)-ordinary,ordinary)
    sample=sorted(sizes-set(range(1000,20000)))
    print("graph H values, edges:",len(sample),sum(map(graph,sample)))
