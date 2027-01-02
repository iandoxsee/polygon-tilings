"""Independent floating-point diagnostic. The integer certificate is frontier40.py."""
import math as M
import csv
from collections import Counter

def check(n,ps,lo):
    ph=M.prod(p-1 for p in ps)
    W=2**(len(ps)-1)
    L=M.log(n)
    # Test the lower ends of the three height intervals directly.
    real=lo*ph-W*(2*lo+3*M.log(2))-L
    small=lo*ph-W*L-M.log(2)-M.log(10**15/2)
    B=n if n%2 else n//2
    large=4*ph-W*L-2*M.log(2)-4*178.88*(.5*M.log(B)+1.18)**2
    m=u=1
    for p in sorted(ps,key=lambda q:(q!=5,q))+[1]:
        k=n//m
        if k>=30 and (n%5 or m%5==0):
            def price(h):
                return u*(.6761*k*h+110+20.3*M.log(m)+10.15*h)
            if real>price(lo): real=M.inf
            if small>price(lo): small=M.inf
            if large>price(4): large=M.inf
            if real==small==large==M.inf:return True,True
        m*=p
        u*=p-1
    m=1
    for j,p in enumerate(ps):
        k=n//m
        if k<31: break
        def surplus(h):
            old=sum(k*h/q+M.log(2) for q in ps[j:])
            fees=(1.5*h+5.6 if m==1 else h+5.2)
            return .052*k*h-old/2-fees-M.log(m)
        if surplus(lo)>0:small=M.inf
        if surplus(4)>0:large=M.inf
        m*=p
    return real==M.inf, small==large==M.inf

def main():
    low=set(map(int,open('low40.txt')))
    left={int(r['index']):r['unsettled'] for r in csv.DictReader(open('residual40.csv'))}
    cnt=Counter()
    # Sieve by all prime divisors instead of using least-prime factorization.
    end=1500000
    factors=[[] for _ in range(end)]
    for p in range(2,end):
        if not factors[p]:
            for n in range(p,end,p):factors[n].append(p)
    for n in range(31,end):
        ps=factors[n]
        if M.prod(ps)!=n:continue
        if len(ps)==1 and n>=83:cnt['prime']+=1;continue
        tag=left.get(n,'cleared')
        cnt[tag]+=1
        if tag=='both':continue
        r,c=check(n,ps,3 if n in low else 1/3)
        if not r or not c and tag!='complex':
            raise ArithmeticError((n,r,c,tag))
    print('Independent comparison passed',cnt)

if __name__=='__main__':main()
