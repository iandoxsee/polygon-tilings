"""Audit local torsion at all places and both odd twists. Field setup from finite-density.py."""
from math import gcd, isqrt
from itertools import count
from collections import Counter

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def run(n):
    f=next(i for i in count(1) if pow(2,i,n) in (1,n-1))
    assert f>4
    q=2**f
    # Find a polynomial with a cycle covering every nonzero element.
    for poly in range(q+1,2*q,2):
        xs=[]
        u=1
        for _ in range(q-1):
            xs.append(u)
            u<<=1
            if u>=q:u^=poly
            if u==1: break
        if u==1 and len(xs)==q-1: break
    assert set(xs)==set(range(1,q))
    log=[0]*q
    for i,u in enumerate(xs):log[u]=i
    xs*=2
    def mul(x,y): return xs[log[x]+log[y]] if x and y else 0
    def inv(x):
        assert x
        return xs[q-1-log[x]]
    def trace(x):
        t=0
        for _ in range(f):t=mul(t,t)^x
        assert t in (0,1)
        return t
    traces=[trace(i) for i in range(q)]
    def dickson(x,k):
        a,b=0,x
        for i in bin(k)[2:]:
            t=mul(a,b)^x
            if i=='1':a,b=t,mul(b,b)
            else:a,b=mul(a,a),t
        return a
    ps=[p for p in range(2,n+1) if prime(p) and n%p==0]
    t=next(i for i in range(2,q) if not dickson(i,n)
           and all(dickson(i,n//p) for p in ps))
    eta=[0,t]
    for i in range(2,n+2): eta.append(mul(t,eta[-1])^eta[-2])
    assert eta[-2:]==[0,t] and len(set(eta))==n//2+1
    labels=[i for i in range(1,n//2+1) if gcd(i,n)==1]
    seen=set()
    reps=[]
    for i in labels:
        if i in seen:continue
        reps.append(i)
        for j in range(f):
            k=i*2**j%n
            seen.update([k,n-k])
    assert len(seen)==2*len(labels)

    stats=Counter()
    def arm(a,b):return mul(b,inv(a^b))
    def check(a,b,c,d):
        r=arm(a,c)^arm(b,d)
        t=arm(a,d)^arm(b,c)
        s=arm(a,b)^arm(c,d)
        w=inv(a^1)^inv(b^1)^inv(c^1)^inv(d^1)
        pairs=[(mul(a,b),mul(c,d)),(mul(a,d),mul(b,c)),(mul(a,c),mul(b,d))]
        for i,h in enumerate([0,w,w^mul(w,w)]):
            x,y=r^t,r^h^1
            u,v=r^h,r^s
            zeros=[not (x or y),not (u or v),not ((x^u) or (y^v))]
            assert zeros==[(g==l and h==0) for g,l in pairs]
            if any(zeros):
                stats[i]+=1
                assert i==0, "invisible at an odd center"
        return any(g==l for g,l in pairs)
    # Evaluate all places. Each label contributes to the count only once.
    for c in labels:
        if len({eta[1],eta[2],eta[c],eta[4*c%n]})<4:continue
        stats['valid']+=1
        bad=False
        bits=[0]*3
        for i in reps:
            vs=eta[i],eta[2*i%n],eta[c*i%n],eta[4*c*i%n]
            bad |= check(*vs)
            for k in range(3):
                x,y,z,w = (a if k==0 else inv(a^(k-1)) for a in vs)
                bits[k]|=traces[mul(x^y,z^w)]
        stats['bad']+=bad
        stats['joint']+=int(all(bits) and not bad)
    assert stats['bad']<=11*len(reps)
    print(n,f,len(reps),stats['valid'],stats['valid']*len(reps),
          stats[0],stats[1],stats[2],stats['bad'],stats['joint'],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print('N f r valid places_checked lost_0 lost_minus lost_plus labels_lost joint_local_terminal')
    for n in (31,33,63,65,127,129,255,257,511,513,1023,1025,2047,2049,4095,4097,8191,8193):
        run(n)
