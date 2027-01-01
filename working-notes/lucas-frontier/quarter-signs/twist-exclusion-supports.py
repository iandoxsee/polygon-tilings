"""Other squarefree supports through 678. Run from the source directory."""
import sys
from pathlib import Path
from math import gcd,prod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sieve'))
import rational_halves as a
import audit_rational_halves as b
import composite_halves as c
import audit_composite_halves as d
import twelve, audit_twelve
from twelve import primes
from count_bases import support,covered

# Identical split test to ../sieve/twelve.py with additional rows.
def split(n,t,r,l):
    assert (l-1)%n==0 and primes(l)==[l] and l%2==1
    if n not in (183,651):
        p,q,a,b,y={663:(13,17,15,4,437),615:(5,41,11,4,7014),145:(5,29,7,2,332),435:(5,29,7,2,1150),
            205:(5,41,11,4,2084),221:(13,17,15,4,437),445:(5,89,13,4,2922)}[n]
        assert n%(p*q)==0 and (l-1)%(8*n)==0
        assert a*a-p*b*b==q and y*y%l==p and pow(a+b*y,(l-1)//2,l)==l-1
    fold=lambda x:min(x%n,-x%n)
    ids={x for x in range(1,n//2+1) if gcd(x,n)==1}
    if n not in (183,651):
        h=len(ids)//r
        assert h&(h-1)==0 and len({fold(x*x) for x in ids})*4==len(ids)
    groups=[]
    while ids:
        a=min(ids)
        o=[fold(a*pow(t,i,n)) for i in range(r)]
        groups.append(o)
        ids-=set(o)
    w=next(x for x in range(2,l) if pow(x,n,l)==1 and all(pow(x,n//q,l)!=1 for q in primes(n)))
    eta=lambda i:(pow(w,i,l)+pow(w,-i,l))%l
    S={i*i%l for i in range(1,l)}
    for c in [0,1,-1]:
        G=[[(eta(i),((1+c*eta(i))%l) in S) for i in o] for o in groups]
        hits=[]
        for z in range(l+1):
            patterns=[]
            for o in G:
                v=None
                for x,bit in o:
                    a=(z-x)%l if z<l else 1
                    if not a:continue
                    k=(a in S)^bit
                    if v==None:v=k
                    elif v!=k:break
                else:
                    patterns.append(v)
                    continue
                break
            else:
                assert len(set(patterns))==1
                hits.append(z)
        assert hits==([2,l-2,l] if c==0 else [(-c)%l])
        assert not any(z==x for z in hits for o in G for x,_ in o)
        print('split',n,l,c,hits,flush=True)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Leave assertions enabled")
    if not sys.argv[1:] or '663' in sys.argv[1:]:
        twelve.split=split
        twelve.audit(663,13,3,103,15913)
        audit_twelve.audit(663,13,3,103,15913)
    if not sys.argv[1:] or '615' in sys.argv[1:]:
        twelve.split=split
        twelve.audit(615,41,5,286,44281)
        audit_twelve.audit(615,41,5,286,44281)
    if not sys.argv[1:] or 'quartets' in sys.argv[1:]:
        new=set()
        for n in range(609,679,2):
            ps=support(n)
            if prod(ps)!=n or n in (611,615,651,663):continue
            m,k=(a,b) if len(ps)==1 else (c,d)
            for fn in (k.audit,m.check):
                row=fn(n)
                print(n,row,flush=True)
                assert row=="1 1 1 1 1 1 1 1 1"
            new.add(n)
        for n in range(607,679):
            N=prod(p for p in support(n) if p!=2)
            assert covered(n) or 501<=N<=603 or N in new|{607,611,615,651,663}
