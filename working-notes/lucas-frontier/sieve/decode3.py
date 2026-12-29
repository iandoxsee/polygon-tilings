"""Ordinary targets only. Recover labels from the linear identities before
trying any individual inverse. Cross-check against the four-floor system.
"""
from pair_span import prime,system
from collections import Counter


def audit(s):
    m=3*s
    n=s//2
    units,rows,labels,targets=system(3,s)
    inv=pow(3,-1,s)
    def top(i,k):
        return k+s*((i-k)*pow(s,-1,3)%3)
    def f(x):
        return x%s%2
    q=s.bit_length()
    # Verify the formula on the complete ordinary target family.
    for idx,(l,_) in enumerate(labels):
        if l==0:continue
        req={r:t>>idx&1 for r,t in zip(rows,targets)}
        ll=lambda k:req.get((s,k%s),0)
        z=2*pow(3*l,-1,s)%s
        x=2*pow(s*l,-1,3)%3
        if z>n:z,x=s-z,3-x
        mm=lambda k:ll(k)^ll(k*inv)
        for k in range(1,s):
            j=ll(k*pow(2,-1,s))^ll(pow(2,-1,s))
            t=req.get((m,top(1,k)),0)
            assert t==j*(1^mm(k))^((mm(k)^mm(1)) if x==1 else 0)
            assert t^req.get((m,top(2,k)),0)==mm(k)
    stats=Counter()
    hits=[]
    check=[]
    for b in range(s):
        a=3*b
        # bit zero encodes a constant, bit j encodes X_j
        B={(d,u): sum((((u-1)*j+a)//d+u*j//d+j//d+a//d)%2 << j
                      for j in units) for d,u in rows}
        L=lambda k:B.get((s,k%s),0)
        E=lambda i,k:B.get((m,top(i,k%s)),0)
        T=[B[3,2]^1]+[L(k)^L(-k)^1 for k in range(1,n+1)]
        T+=[E(1,k)^E(2,-k)^1 for k in range(1,s)]
        T+=[E(1,k)^E(2,k)^L(k)^L(k*inv) for k in range(1,s)]
        piv={}
        def reduce(x):
            while x and x.bit_length() in piv:
                x^=piv[x.bit_length()]
            return x
        for x in T:
            x=reduce(x)
            if x:piv[x.bit_length()]=x
        candidates=set()
        if 1 in piv:
            stats['inconsistent']+=1
        else:
            # Augment pivot rows by one mask per dyadic digit.
            # Each dependent row supplies an affine check on the digits.
            extra={}
            checks=[]
            for r in range(2,q+1):
                x=L(pow(2,-r,s))^L(pow(2,-1,s))
                y=1<<(q-r)
                while x>=2:
                    k=x.bit_length()
                    if k in piv:x^=piv[k]
                    elif k in extra:
                        z,w=extra[k]
                        x^=z
                        y^=w
                    else:
                        extra[k]=x,y
                        break
                else:
                    checks.append((x,y))
            stats[len(extra)]+=1
            # Full linear image of lower answers, including constant.
            lm=[L(k) for k in range(s)]
            for k in sorted(piv,reverse=True):
                lm=[x^piv[k] if x.bit_length()>=k and (x>>(k-1)&1)
                    else x for x in lm]
            space={0,1}
            for x in lm:
                if x not in space:space|={x^w for w in space}
            stats['full '+str(len(space).bit_length()-2)]+=1
            assert len(space)<=4
            def product(x,y):
                if x==y or y==1:return x
                if x==1:return y
                if not x or not y or x^y==1:return 0
                raise AssertionError
            for e in range(2):
                trial=dict(piv)
                M=lambda k:lm[k]^lm[k*inv%s]
                for k in range(1,s):
                    j=lm[k*pow(2,-1,s)%s]^lm[pow(2,-1,s)]
                    x=E(1,k)^product(j,1^M(k))^((M(k)^M(1)) if e else 0)
                    while x and x.bit_length() in trial:x^=trial[x.bit_length()]
                    if x:trial[x.bit_length()]=x
                if 1 not in trial:
                    print('quadratic relaxation',s,b,e,flush=True)
            # brute scan for audit only
            for z in range(1,n+1):
                h=(z<<q)//s
                if any((h&y).bit_count()%2!=x for x,y in checks):continue
                trial=dict(piv)
                for k in range(1,n+1):
                    x=L(k)^f(z)^f(z*pow(k,-1,s))
                    while x and x.bit_length() in trial:x^=trial[x.bit_length()]
                    if x:trial[x.bit_length()]=x
                if 1 not in trial:
                    candidates.add(z)
                    hits.append((s,b,z))
        # direct individual target comparison
        basis={}
        bad=0
        for row,v in zip(rows,targets):
            x=B[row]
            while x and x.bit_length() in basis:
                y,w=basis[x.bit_length()]
                x^=y
                v^=w
            if x:basis[x.bit_length()]=x,v
            else:bad|=v
        for i,(l,_) in enumerate(labels):
            if not l or bad>>i&1:continue
            z=2*pow(3*l,-1,s)%s
            assert min(z,s-z) in candidates
            check.append((s,b,l))
    return stats,hits,check

if __name__=='__main__':
    stats=Counter()
    hits=[]
    check=[]
    for s in range(5,90,2):
        if prime(s):
            c,h,t=audit(s)
            stats.update(c)
            hits+=h
            check+=t
    print(stats)
    print(hits)
    print(check)
