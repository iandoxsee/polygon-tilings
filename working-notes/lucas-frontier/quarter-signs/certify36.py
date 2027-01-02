"""Build small, deterministic certificates. Run audit36.py separately."""
from relations36 import CASES,residual,liftlog
from rank36 import bound
from infinity36 import rank, direction, curve
from pathlib import Path
import json,sys

def certificate(p):
    local=[]
    k,r=bound(p,proof=local)
    assert (k,r)=={31:(7,5),41:(9,9)}[p]
    pairs=[]
    rows=[]
    for E,F in CASES[p]:
        v=liftlog(p,E,F)
        assert v==[-x%9 for x in liftlog(p,E,F,rev=True)]
        pairs.append([residual(p,E,27,True),residual(p,F,27,True),v])
        rows.append(v)
    if p==41:
        b=[0,1,2,2,0,0,1,2]
        z=[sum(x*y for x,y in zip(b,v))%9 for v in zip(*rows)]
        assert z==[3,0,3,0,0,3,6,3,0]
        rows[-1]=[x//3 for x in z]
    g=len(rows[0])
    assert rank(rows)==len(rows) and rank(rows+[[0]*(g-1)+[1]])>len(rows)
    # Independent first digits of the rational anchor classes
    for a in [None,0,1,2,3]:
        H=curve(p)
        if a!=None and sum(x*a**i for i,x in enumerate(H))!=1:continue
        N,v=direction(H,a,20000)
        assert rank(rows+[v])==len(rows)
    print('p',p,'dyadic tests',k,'rank ceiling',r,'known independent directions',len(rows),
          'augmented rank',len(rows)+1)
    return [local,pairs]

if __name__=='__main__':
    data={str(p):certificate(p) for p in CASES}
    s=json.dumps(data,separators=(',',':'))+'\n'
    path=Path('certificate36.json')
    if '--write' in sys.argv:path.write_text(s)
    assert s==path.read_text()
