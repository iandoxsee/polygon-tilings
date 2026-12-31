"""Reproduce the signed Lucas census. Python 3.10+, standard library only.
Ian Doxsee used Astra 6.3 extensively. See README.md for sources and limits.
Usage: python3 census.py [--long]  (optional long CSV is about 130 MB).
"""
from collections import Counter
from math import gcd, isqrt
from itertools import product
from pathlib import Path
import csv, sys, zipfile
B=1000
axis=range(-B,B+1)
# Codes are mutually exclusive. In each row: description, eventual basis, 31 basis.
legend={
 'Z':('P or Q zero','out','out'),
 'G':('nonzero and not coprime','out','out'),
 'D':('repeated roots or torsion ratio','out','out'),
 'C':('nonreal roots, partial results only','partial','open'),
 'X':('real roots, even P and odd Q, partial only','partial','open'),
 'Y':('real roots, 16 divides Q, partial only','partial','open'),
 'A':('odd P and Q','lean','lean'),
 'B':('4 divides Q, 16 does not, small cutoff','lean','lean'),
 'E':('4 divides Q, 16 does not, extended cutoff','lean','table+checks'),
 'F':('4 divides Q, 16 does not, eventual','lean','open'),
 'H':('positive higher square, small cutoff','lean','lean'),
 'I':('positive higher square, extended cutoff','lean','table+checks'),
 'J':('positive higher square, eventual','lean','open'),
 'W':('Lean eventual, Granville sample from 31','lean','published-transfer'),
 'K':('Granville Theorem 3','published','published'),
 'L':('4 divides P and Q is a positive odd square','draft','draft'),
 'N':('Pell conic and nine families','draft','draft'),
 'S':('sample of a Lean family','lean-transfer','lean-transfer'),
 'T':('sample of a Lean family, eventual','lean-transfer','open'),
 'U':('sample of Granville Theorem 3','published-transfer','published-transfer'),
 'V':('sample of a research draft','draft-transfer','draft-transfer'),
}
def square(n):
    return n>=0 and isqrt(n)**2==n
# D=1,3 have small Lean bounds. With D=5,7,11,13,15 use the
# larger of the two sign cutoffs from cutoff-lean.md in the 4D column.
cut={1:(13,25),3:(13,25),5:(25,49),7:(31,49),11:(61,121),13:(35,49),15:(25,49)}
def depth(p,q,high):
    v=isqrt(q) if high else None
    t=v*(p+2*v) if high else q if q>0 else -q*(p*p-4*q)
    assert t%4==0 and t%16
    dbl=int(t%8==0)
    t//=4<<dbl
    for d in cut:
        if t%d==0 and square(t//d):
            return d,cut[d][dbl]
    return 0,0

def rule(p,q):
    """p is |P|. No samples yet."""
    if p==0 or q==0:return 'Z'
    if gcd(p,q)!=1:return 'G'
    if q==1 and p in (1,2):return 'D'
    if p*p<4*q:return 'C'
    if q%2:
        if p%2:return 'A'
        if p%4==0 and square(q):return 'L'
        if p%4==2 and square(-q) and square(((p//2)**2-q)//2):return 'N'
        return 'X'
    if q%4==2:return 'K'
    high=q%16==0
    if high and not (square(q) and isqrt(q)%4==0 and isqrt(q)%16):return 'Y'
    d,_=depth(p,q,high)
    return ('HIJ' if high else 'BEF')[0 if d in (1,3) else 1 if d else 2]

def samples():
    # For real roots and p>0, V_d strictly increases for d>=1 in
    # the eligible cases. Also |Q|^d>=|Q|. See README.
    dest={}
    for q in range(-isqrt(B),isqrt(B)+1):
        for p in range(1,B+1):
            tag=rule(p,q)
            if tag not in 'ABEFHIJKLN':continue
            u,v=2,p
            stride=1
            while True:
                u,v=v,p*v-q*u
                stride+=1
                w=q**stride
                if v>B or abs(w)>B:break
                assert v>u and gcd(v,w)==1 and v*v>4*w
                status='S' if tag in 'ABH' else 'T' if tag in 'EFIJ' else 'U' if tag=='K' else 'V'
                dest.setdefault((v,w),[]).append((status,p,q,stride,tag))
    return dest

def witness_check(p,q,stop):
    # Remove Delta primes and primes shared with terms at maximal proper divisors.
    z=[0,1]
    for n in range(2,stop):
        z.append(p*z[-1]-q*z[-2])
        if n<31:continue
        w=abs(z[n])
        assert w
        for m in [p*p-4*q]+[z[n//r] for r in range(2,n+1) if n%r==0 and
            all(r%j for j in range(2,isqrt(r)+1))]:
            g=gcd(m,w)
            while g>1:
                w//=g
                g=gcd(w,g)
        assert not square(w),(p,q,n)
    return max(stop-31,0)

def classify():
    sources=samples()
    data={}
    checks=0
    byrule=Counter()
    for p in range(B+1):
        for q in axis:
            key=(p,q)
            tag=rule(p,q)
            if tag in 'EI':
                _,cutoff=depth(p,q,tag=='I')
                checks+=witness_check(p,q,(cutoff+1)//2 if tag=='I' else cutoff)
            if key in sources:
                best=min(s[0] for s in sources[key])
                # Restrict the precedence policy to actual overlaps in this box.
                if tag=='F' and best=='U':
                    byrule[(tag,'W')]+=2
                    tag='W'
                elif tag in 'XY' or (best=='S' and tag in 'EFIJLN'):
                    byrule[(tag,best)]+=2
                    tag=best
            data[key]=tag
    print('Sample replacements:',byrule,'Finite index checks at positive P:',checks)
    return data,sources

def write():
    data,sources=classify()
    stats=Counter()
    with open('pairs.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['P / Q',*axis])
        for p in axis:
            row=[data[abs(p),q] for q in axis]
            out.writerow([p]+row)
            stats.update(row)
    with open('legend.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['code','description','eventual','from_31','ordered_pairs'])
        for code,item in legend.items():
            out.writerow([code,*item,stats[code]])
    with open('samples.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['absolute_P','Q','chosen_code','sample_code','source_P','source_Q','stride','source_rule'])
        for k in sorted(sources):
            for src in sources[k]:out.writerow([*k,data[k],*src])
    assert sum(stats.values())==(2*B+1)**2
    for c in legend:print(c,stats[c],legend[c][0])
    for i in (1,2):
        counts=Counter()
        for c in stats:counts[legend[c][i]]+=stats[c]
        print(('eventual' if i==1 else '31'),counts)
    if '--long' in sys.argv:
        with open('ordered-pairs.csv','w',newline='') as f:
            out=csv.writer(f)
            out.writerow(['P','Q','Delta','code','eventual','from_31'])
            for p,q in product(axis,repeat=2):
                c=data[abs(p),q]
                out.writerow([p,q,p*p-4*q,c,*legend[c][1:]])
    with zipfile.ZipFile('lucas-census.zip','w') as archive:
        for path in ('pairs.csv','legend.csv','samples.csv','census.py','audit.py','README.md','coverage.svg'):
            if Path(path).exists():
                archive.writestr(zipfile.ZipInfo(path),Path(path).read_bytes(),
                                 compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    write()
