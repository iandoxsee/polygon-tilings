"""Compare component traces with transferred formulas on primitive powers."""
from math import gcd, isqrt
from itertools import count
from collections import Counter

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def run(n,all_ratios):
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
    def frob(x,j):
        return xs[log[x]*pow(2,j%f,q-1)%(q-1)] if x else 0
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
    ms=[m for m in range(3,f*f+1,2) if prime(m) and n%m][:f]
    assert len(ms)==f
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
    for a in (range(1,f) if all_ratios else [2]):
        if a!=2 and 4*a%f==0:continue
        for center in ('infty',0,1):
            X=[0]*n
            for c in labels:
                X[c]=X[n-c]=eta[c] if center=='infty' else inv(eta[c]^center)
            def direct(i,c):
                return traces[mul(X[i]^X[2*i%n], X[i*c%n]^X[(i*c<<a)%n])]
            def h(i):
                y=X[i]^mul(X[i],X[i])
                return y^frob(y,-a)
            assert all(h(i) not in (0,1) for i in labels)
            for c in labels:
                bits=[traces[mul(h(i%n),X[i*c%n])] for i in ms]
                assert bits==[direct(i%n,c) for i in ms]
                if not any(bits): stats['weak']+=1
                if not any(direct(i,c) for i in reps):
                    assert not any(bits)
                    stats[center]+=1
                stats['total']+=1
    print(n, f,'+' if pow(2,f,n)==n-1 else '-',len(reps),stats['total'],
          stats['weak'],stats['infty'],stats[0],stats[1],flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print('N f torus(q±1) r checks pass_dilations zero_infty zero_even zero_odd')
    for n in (31,33,63,65,85,127,129,255,257,511,513,1023,1025,4095,4097,16383,16385):
        run(n,n<=513)
