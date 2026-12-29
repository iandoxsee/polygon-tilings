"""Relative signature tests, Python 3 and SymPy."""
from math import gcd
from sympy import factorint,primitive_root
from sympy.ntheory.modular import crt

def generators(n):
    mods = [p**a for p,a in factorint(n).items()]
    for m in mods:
        gen=[int(primitive_root(m))] if m%2 or m<8 else [-1,5]
        for u in gen:
            g=int(crt(mods,[u if x==m else 1 for x in mods])[0])
            yield g+n*(1-g%2)
def rank(rows, lim):
    tab={}
    for row in rows:
        while row:
            v=row.bit_length()
            if v in tab: row^=tab[v]
            else:
                tab[v]=row
                break
        if len(tab)==lim: break
    return len(tab)
def layer(n,p):
    units=[j for j in range(1,n//2+1) if gcd(j,n)==1]
    goal=len(units)//p*(p-1)
    s=1+n//p
    def rows():
        for g in generators(n):
            c=[0]*(n+1)
            for j in range(1,n):
                c[j]=(g*j//n ^ g*(s*j%n)//n)%2
            for j in range(1,n//2+1):
                yield int(''.join(str(c[k*j%n]) for k in units),2)
    return goal-rank(rows(),goal)

def top(n,g,r):
    units=[j for j in range(1,n//2+1) if gcd(j,n)==1]
    goal=len(units)//r*(r-1)
    if g%2==0: g+=n
    c=[(g*j//n ^ g*(g*j%n)//n)%2 for j in range(n)]
    rows=(int(''.join(str(c[k*j%n]) for k in units),2) for j in units)
    return goal-rank(rows,goal)

if __name__=='__main__':
    from collections import Counter
    assert __debug__
    cnt=Counter()
    bad={}
    for d in range(9,2001):
        if d%4==2: continue
        for p,a in factorint(d).items():
            if p==2 or a<2: continue
            r=layer(d,p)
            t=top(d,1+d//p,p)
            assert (r==0)==(t==0), (d,p,r,t)
            cnt['pairs']+=1
            cnt['pass']+=r==0
            cnt['square']+=a==2
            cnt['square passes']+=a==2 and r==0
            cnt['mixed']+=d!=p**a
            cnt['mixed passes']+=d!=p**a and r==0
            if r:
                bad.setdefault(p,(d,r))
    print(dict(cnt))
    print('Deficits at 252:', layer(252,3), top(252,85,3))
    print('First positive deficits by p (conductor, deficit):', bad)
