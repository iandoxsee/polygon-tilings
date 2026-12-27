"""Exact coordinate generator for four extremal tiling families, Python 3.10+.

A tile (x,y,s) has vertices (x,y), (x+s,y), (x,y+s) in an axial
basis at 60 degrees. Piece count is the requested board order.
"""
from pathlib import Path
from math import gcd
import json

SHIFTS={'hexagon':0,'trapezoid':3,'parallelogram':4,'triangle':4}

def seed(n):
    if n<11 or n in (12,13,16):
        raise ValueError(f'The extremal hexagon family does not include n={n}.')
    if n in (14,17,27,41):
        return json.loads(Path(__file__).with_name('special.json').read_text())[str(n)]
    h=n-2
    a=[1,0,-1,-1,1]
    while len(a)<h+2:
        a.append(a[-1]-a[-2]+a[-4]-a[-5])
    u,v=[a[j-1]-a[j-2]-a[j-3]+a[j-4] for j in (h,h+1)]
    divisor=gcd(u,v)
    if not divisor:raise ArithmeticError('Unexpected singular boundary equations')
    u,v=u//divisor,v//divisor
    s=[u*a[d+1]-v*a[d] for d in range(h,-1,-1)]
    Q=s[1]-s[3]-s[0]
    if Q==0:raise ArithmeticError('Degenerate triangle')
    if Q<0:Q=-Q;s=[-z for z in s]
    C,E,A=-s[0],-s[4],s[1]
    reps=[abs(s[i]) for i in range(h) if h-i not in (4,5)]
    check=reps+[Q-C,Q-E,Q]
    if min(check)==0 or len(set(check))!=len(check):
        raise ValueError(f'This choice of root does not certify n={n}.')
    # Values at the seven initial vertices and recurrence down the tube.
    v=[0,0,C,-s[3],E-Q,0,Q-C]
    for i in range(h):v.append(-v[i]-v[i+2])
    r=(v[6],v[1],v[2])
    def tile(t):
        x,y,z=[r[j]-v[k] for j,k in enumerate(sorted(t,key=lambda i:i%3))]
        return x,y,Q-x-y-z
    def mirror(t):return tuple(h+6-i for i in t)
    triples=[(i,i+5,i+7) for i in range(h) if i!=1]
    triples.extend([(1,3,5),mirror((0,1,5)),mirror((1,2,6))])
    H=[tile(t) for t in triples]
    return Q,C,E,A,H

def make(shape,order):
    n=order-SHIFTS[shape]
    Q,C,E,A,H=seed(n)
    X,Y=Q-C,Q-E
    D=X+Y-Q
    tiles=[tuple(t) for t in H]
    if shape!='hexagon':
        tiles.extend([(0,0,A),(X,0,-X),(0,Y,-Y)])
        if shape=='triangle':tiles.append((X,Y,-D))
        elif shape=='parallelogram':tiles.append((X,-X,Q))
    bounds={
        'hexagon': [(0,X),(0,Y),(A,Q)],
        'trapezoid': [(-Y,X),(-X,Y),(0,Q)],
        'triangle': [(-Y,X),(-X,Y),(0,X+Y)],
        'parallelogram': [(-Y,X+Q),(-X,Y),(0,Q)]
    }
    return dict(shape=shape,order=order,bounds=bounds[shape],tiles=tiles)

if __name__=='__main__':
    import argparse,sys
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('shape',choices=SHIFTS)
    parser.add_argument('order',type=int)
    args=parser.parse_args()
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    print(json.dumps(make(args.shape,args.order)))
