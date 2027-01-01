"""Symbolic reduction and binary span test. Run python3 check_leaf15.py."""
from check_q15_eight import add,roots,at
from ast import literal_eval
from pathlib import Path
from math import gcd,lcm
from functools import cache
from check_d15 import primes,index,local,reduced
cert=literal_eval(Path(__file__).with_name("leaf15.txt").read_text())
assert all(1<=i<=34 for i,t in cert)
combined=add(cert)
maps=[m for k,m in combined if k=='f']
errors=[m for k,m in combined if k=='D']
assert (len(combined),len(maps),len(errors))==(78,48,30)
pairs=sorted(set(map(roots,maps)))
assert len(pairs)==32
endpoints=set(v for pair in pairs+errors for v in pair)
leaf=(1,-2)
assert [t for t in maps if leaf in roots(t)]==[(0,15,1,-2)]
assert sorted(t for t in errors if leaf in t)==[((0,1),leaf),(leaf,(1,0))]
pairs.remove(((0,1),leaf))
pairs.insert(0,((0,1),leaf))
@cache
def order4(p):
    x,k=4%p,1
    while x!=1:x=x*4%p;k+=1
    return k
def h4(p,others):
    d=order4(p)
    return (p-1)//d*gcd(d,lcm(*(order4(q) for q in others)))
@cache
def passes(p,h):
    assert (p-1)%h==0
    if p<11 or h>p//2:return False
    bad={-b*pow(a,-1,p)%p for a,b in endpoints if a%p}
    if len(bad)!=len(endpoints)-1:return False
    for g in range(2,p):
        powers=[pow(g,j,p) for j in range(p-1)]
        if len(set(powers))==p-1:break
    log={a:i%h for i,a in enumerate(powers)}
    basis={}
    for x in range(p):
        if x in bad:continue
        ls={v:log[(v[0]*x+v[1])%p] for v in endpoints}
        vector=sum(1<<(i*h+(ls[u]-ls[v])%h) for i,(u,v) in enumerate(pairs))
        t=reduced(vector,basis)
        if t:basis[t.bit_length()]=t
        if t and t.bit_length()<=h and all(not reduced(1^(1<<a),basis) for a in range(1,h)):
            return True
    return False
if __name__=='__main__':
    assert __debug__
    print('certificate',len(cert),'inputs,',len(maps),'maps,',len(errors),'support terms,',len(pairs),'pairs,',len(endpoints),'endpoints')
    print(sorted(endpoints))
    ps=primes(2000)
    print('primes qualified',sum(passes(p,h4(p,())) for p in ps),'of',len(ps))
    print('eligible with smallest h',[(p,h4(p,())) for p in ps if passes(p,h4(p,()))][:12])
    print('new seeds missed by 25 criterion',[(p,h4(p,())) for p in ps if passes(p,h4(p,())) and not local(p,index(p,()))])
    assert len(endpoints)==18
    assert order4(71)==35 and passes(71,2)
    A=[3,5,7,8,11,12,17,19,20,26]
    for i,((a,b),(c,e)) in enumerate(pairs):
        signs=[pow((a*t+b)*(c*t+e),35,71) for t in A]
        assert 0 not in signs and signs.count(70)%2==(i==0)
    qs=[p for p in primes(9000) if p%71==1 and p%5!=1 and p%7!=1]
    assert h4(71,tuple(qs))==2
    print('explicit combination at 71 OK, auxiliary primes',qs)
