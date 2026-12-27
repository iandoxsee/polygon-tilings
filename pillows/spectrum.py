"""Exact finite lemmas for the pillow gcd formula. Standard library only."""
from functools import lru_cache
from math import gcd, lcm
from factors import trace_table

if not __debug__:
    raise RuntimeError("Enable assertions")

trace = lru_cache(None)(trace_table)


def gaps(d):
    for a in range(1, d//3 + 1):
        for b in range(a, (d-a)//2 + 1):
            if gcd(a,b,d) == 1:
                yield a,b,d-a-b


def terms(g, scale=1):
    return tuple((sign*x*scale,1) for x in g for sign in (1,-1))


def zero(d, f):
    # The Laurent polynomial is real under every embedding.
    tr = trace(d)
    return sum(a*b*tr[(i+j)%d] for i,a in f for j,b in f) == 0


def rational():
    hits = []
    for d in range(3,841):
        if all((210*k)%d for k in range(1,5)):
            continue
        tr = trace(d)
        for g in gaps(d):
            num = 3*tr[0] + 2*sum(tr[i] for i in g)
            v,r = divmod(num,tr[0])
            if r or v not in (2,3,4,5,6):
                continue
            if zero(d, terms(g) + ((0,3-v),)):
                hits.append((v,d,g))
    print("Rational gaps", sorted(hits))
    assert sorted(hits) == [
        (2,7,(1,2,4)), (2,12,(1,4,7)), (2,30,(1,11,18)),
        (2,30,(6,7,17)), (3,8,(1,2,5)), (4,6,(1,1,4))]


def bracket(i, sign=1):
    return ((i,sign),(-i,sign))


def even_case():
    hits = []
    # u primitive of even order h, v a power of u. No factor 3.
    for h in range(2,241,2):
        if h%3 == 0 or all((30*k)%h for k in range(1,9)):
            continue
        for i in range(h):
            if gcd(i,h) & (gcd(i,h)-1):
                continue  # the two odd parts must agree
            # W-U and W-V, with u=zeta_h and v=u^i.
            diff = bracket(1,-1) + bracket(i)
            for label,extra in [('U',((0,1),)), ('V',bracket(2*i,-1))]:
                if zero(h, diff+extra):
                    hits.append((label,h,i))
    print("Even case", hits)
    assert hits == [('V',4,0), ('V',8,1), ('V',8,7), ('U',10,2), ('U',10,8)]


def common(d,e):
    # Compare primitive triples at orders d and e via exact traces.
    h = lcm(d,e)
    tr = trace(h)
    def table(k):
        out = {}
        for g in gaps(k):
            f = terms(g,h//k)
            s = sum(tr[i%h] for i,a in f)
            t = sum(tr[(i+j)%h] for i,a in f for j,b in f)
            if s*s != tr[0]*t:
                out.setdefault((s,t),[]).append((g,f))
        return out
    a,b = table(d),table(e)
    return sorted((x,y) for key in a.keys() & b.keys()
                  for x,f in a[key] for y,g in b[key]
                  if zero(h,f+tuple((i,-c) for i,c in g)))


def mixed():
    for q in (1,5,7,35):
        assert not common(2*q,3*q)
    for d,e,expected in [
        (16,24,[((1,6,9),(5,6,13)), ((2,3,11),(1,6,17))]),
        (15,20,[((1,4,10),(3,4,13)), ((2,5,8),(1,8,11))])]:
        pairs = common(d,e)
        print("Primitive matches at",d,e,pairs)
        assert pairs == expected
        for j,k in enumerate((d,e)):
            for g in {p[j] for p in pairs}:
                f = terms(g)
                sq = tuple((i+j,1) for i,a in f for j,b in f)
                # B=A-3 satisfies B^2=2 or B^2+B-1=0.
                rel = sq+((0,-2),) if d==16 else sq+f+((0,-1),)
                assert zero(k,rel)


if __name__ == '__main__':
    rational()
    even_case()
    mixed()
