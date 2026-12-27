"""Cubic recurrence generator for ordinary extremal hexagons.

This template succeeds at all n >= 43, and many smaller n.
The small exceptions are covered by Richter and by ../family.py.
"""
from math import gcd

def rows(h):
    P=[(1,0),(1,0),(0,1)]
    for i in range(3,h+1):
        P.append(tuple(a-b for a,b in zip(P[-1],P[-3])))
    return P

def lengths(h):
    if h<11:raise ValueError('n must be at least 11')
    P=rows(h+4)
    a,b=P[-1]
    s=[b*x-a*y for x,y in P]
    reps=[abs(t) for i,t in enumerate(s[:h]) if i!=1]
    if 0 in reps or len(set(reps))<len(reps):raise ValueError('use a different template')
    d=gcd(a,b)*(1 if s[h+1]>0 else -1)
    return [x//d for x in s]

def ordinary(h):
    s=lengths(h)
    x,y,Q=s[0],s[2],s[h+1]
    v=[0,0,-x,x-y,x]
    for i in range(h):v.append(-v[i]-v[i+1])
    v[h+2]+=Q
    def vals(t):
        return tuple(v[j] for j in sorted(t,key=lambda j:j%3))
    r=vals((h-3,h-2,h+2))
    assert sum(r)==Q>0
    def tile(t):
        a,b,c=[u-w for u,w in zip(r,vals(t))]
        return (a,b,Q-a-b-c)
    black=[tile((i,i+4,i+5)) for i in range(h)]+[
        tile((0,1,2)),tile((2,3,4)),tile((h,h+2,h+4))]
    corners=[black[i] for i in (h-7,h-3,h-2)]
    lc=next(d for x,y,d in corners if x==0 and y==0)
    xc=next(d for x,y,d in corners if x>0 and y==0)
    yc=next(d for x,y,d in corners if x==0 and y>0)
    tiles=[t for t in black if t not in corners]
    return dict(shape='hexagon',order=h,t_perfect=False,
                bounds=[(0,Q-xc),(0,Q-yc),(lc,Q)],tiles=tiles)

if __name__=='__main__':
    import sys,json
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    print(json.dumps(ordinary(int(sys.argv[1]))))
