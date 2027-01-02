"""Inventory of specific all-coefficient paper results. Not a proof checker.
Run from the sibling checkout of the quarter-signs and sieve directories.
"""
from collections import Counter
from pathlib import Path
from math import prod
import csv
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'sieve'))
from count_bases import support,covered

def odd(n):
    return prod(q for q in support(n) if q!=2)

def inventory():
    assert __debug__
    sources={}
    for m in range(1,679,2):
        if odd(m)!=m:continue
        if m<=499:sources[m]='sieve/twelve + small bases'
        elif m<=603:sources[m]='sieve/matched'
        else:sources[m]='twist-exclusion'
    rows=(here/'quartet-scan.txt').read_text().splitlines()+(here/'quartet-1000.txt').read_text().splitlines()
    tested=[]
    for l,r in zip(rows[::2],rows[1::2],strict=True):
        n,*u=l.split()
        m,*v=r.split()
        assert n==m
        n=int(n)
        if n<679:continue
        tested.append(n)
        if u==v==['1']*9:
            sources[n]='two quartet tests'
        else:
            assert u==v and u[:2]==['unit','rank'],(n,u,v)
    assert tested==[m for m in range(679,1001,2) if odd(m)==m]
    stalls=sorted(set(tested)-sources.keys())
    print('679..1000 tested',len(tested),'double passes',len(tested)-len(stalls),'stalls',stalls)
    for n in (709,853):
        assert n in stalls
        sources[n]='cubic-transfer'
    assert 937 in stalls
    sources[937]='orbit-937'
    for n in (827,941):
        assert n in stalls
        sources[n]='genus-anchor'
    for n in (689,703,741,745,763,777,793,813,815,831,897,901,905,915,921,949,995):
        assert n in stalls
        sources[n]='inertia-reduction'
    for n in (679,903):
        assert n in stalls
        sources[n]='paired-core'
    for n in (929,977,1361,1409,1697):
        sources.setdefault(n,'recursive-norm')
    for n in (353,641,3*353,3*641):
        sources.setdefault(n,'relative-norm')
    for n in (1601,1889,2297):
        sources[n]='sign-graph'
    for n in (3*1601,3*1889):
        sources[n]='composite-pairs'
    assert all(odd(n)==n for n in sources)
    return sources

def indices(m,limit):
    def grow(n,qs):
        if not qs:
            if n>30:yield n
            return
        q,*tail=qs
        while n<=limit:
            yield from grow(n,tail)
            n*=q
    yield from grow(m,[2]+support(m))

def main():
    sources=inventory()
    assert all(covered(n) for n in range(31,1001) if odd(n)<=499)
    with (here/'index-census.csv').open('w',newline='') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['index','odd_squarefree_support','prime_factors','paper_source_or_gap'])
        for n in range(31,1001):
            m=odd(n)
            w.writerow([n,m,' '.join(map(str,support(n))),sources.get(m,'unresolved here')])
    gaps=[n for n in range(31,1001) if odd(n) not in sources]
    print('unresolved through 1000',len(gaps),gaps)
    print('all-coefficient draft coverage by type')
    def category(n):
        if n%2==0:return 'even'
        if len(support(n))==1 and odd(n)==n:return 'odd prime'
        return 'odd composite'
    for kind in ['even','odd prime','odd composite']:
        S=[n for n in range(31,1001) if category(n)==kind]
        print(kind,len(set(S)-set(gaps)),'of',len(S))
    first=next(n for n in range(31,10002) if odd(n) not in sources)
    print('initial stretch ends at',first-1,'and the even stretch at',2*first-2)
    pts=[n for m in sources for n in indices(m,10**9)]
    assert len(pts)==len(set(pts))
    assert sorted(n for n in pts if n<=10000)==[n for n in range(31,10001) if odd(n) in sources]
    for L in (678,750,1000,2000,10000,10**6,10**9):
        print('31..',L,sum(n<=L for n in pts),'of',L-30)
    print('distinct supports',len(sources))
    print('by source',dict(Counter(sources.values())))

if __name__=='__main__':main()
