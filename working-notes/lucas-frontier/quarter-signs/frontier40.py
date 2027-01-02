"""Exact integer scan of sufficient conditions for the odd-witness problem.
No Lucas values are computed. Each n is a separate squarefree support.
The analytic and descent inputs are paper arguments, see parity40.md.
"""
from math import prod
from functools import cache
from audit39 import ln

@cache
def loghi(n):
    # For large inputs, round up to 10 leading bits.
    b=max(0,n.bit_length()-10)
    return logpart((n+(1<<b)-1)>>b, b)

@cache
def logpart(m,b):
    x=ln(m)[1]+b*ln(2)[1]
    return (x.numerator*100+x.denominator-1)//x.denominator

def test(n,ps,cheap=False):
    a,b=(1,3) if cheap else (3,1)
    # All logs rounded UP to hundredths. All costs scaled by 10^4.
    ph=prod(p-1 for p in ps)
    L=loghi(n)
    W=1<<(len(ps)-1)
    # Use the unrounded loss *before* dividing by h in arch40.
    # The full numerator is scaled here at h=a/b or h=4.
    B=loghi(n//2 if n%2==0 else n)
    small=b*(100*W*L+360000)
    large=179*(B+236)**2+100*W*L+14000
    real=20000*a*W+b*(21000*W+100*L)
    # Taking the first j primes plus 5 if present is sufficient for the scan.
    # Covers with m containing 5 always rotate. Otherwise descend by fifth
    # powers at the same n before running these tests.
    if n%5==0 and not cheap:ps=[5]+[p for p in ps if p!=5]
    m=phi=1
    for j in range(len(ps)+1):
        if n//m<30:break
        if n%5 or m%5==0:
            M=loghi(m)
            available=10000*ph-(6761*(n//m)+101500)*phi
            bill=(1100000+2030*M)*phi
            # 1/h <= b/a for h >= 3 or h >= 1/3 (cheap mode).
            if a*available>small+b*bill:small=0
            if 4*available>large+bill:large=0
            if a*available>real+b*bill:real=0
            if not (real or small or large):return 'cyclic'
        if j<len(ps):
            m*=ps[j]
            phi*=ps[j]-1
    if real:return 'both' if small or large else 'real'
    # Degree-eight comparison on the same reduced pair. Each omitted q
    # costs <= k h/q + log 2. At a squarefree index k/q is integral.
    ps.sort()
    m=1
    for j in range(len(ps)):
        k=n//m
        if k<31:break
        net=52*k-(1000 if m>1 else 1500)-500*sum(k//p for p in ps[j:])
        cost=(5200 if m>1 else 5600)+10*loghi(m)+350*(len(ps)-j)
        if a*net>b*cost:small=0
        if 4*net>cost:large=0
        if not (small or large):return 'dihedral'
        m*=ps[j]
    return 'complex'

def main():
    from collections import Counter
    from pathlib import Path
    end=1500000
    spf=list(range(end))
    for p in range(2,1300):
        if spf[p]!=p:continue
        for i in range(p*p,end,p):spf[i]=min(p,spf[i])
    counts=Counter()
    low=open('low40.txt','w')
    with Path("residual40.csv").open("w") as f:
        print("index,unsettled",file=f)
        for n in range(31,end):
            k=n
            ps=[]
            while k>1:
                p=spf[k]
                k//=p
                if k%p==0:break
                ps.append(p)
            else:
                tag='prime' if len(ps)==1 and n>=83 else test(n,ps)
                # If the low-height inequality alone could be needed, check
                # this index independently for all h < 3 by modular tests.
                if tag == 'complex' or (tag in ('cyclic','dihedral') and
                        test(n,sorted(ps),True) not in ('cyclic','dihedral')):
                    print(n,file=low)
                counts[tag]+=1
                if tag not in ('prime','cyclic','dihedral'):
                    print(n,tag,sep=',',file=f)
    low.close()
    print(sum(counts.values()),'squarefree bases')
    print(counts)

if __name__=="__main__":
    main()
