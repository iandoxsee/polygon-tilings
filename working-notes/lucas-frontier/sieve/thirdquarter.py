"""Five explicit relations for m=3s at the quarter cutoff. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

# Each entry is a pair (indices of D, indices of V). The argument is j/12.
CERT = [
    ([6,24], [12,18]),
    ([2,10,16,18,30,40,96], [4,8,16,24,36,72]),
    ([2,3,9,10,16,40], [3,4,8,15,16,30]),
    ([3,9,18,36,48,72], [3,12,15,24,36,54]),
    ([9,18,21,30,120], [3,15,24,27,30,36,45,90]),
]

def combination(D,V):
    args=[]
    for j in D:
        args.extend([24-j,24+j,3*j,j])
    for j in V:
        args.extend([18-j,18+j,2*j,4*j])
    # h(-u) = h(u)+d when u is nonzero. For s>132 all negative
    # arguments above are nonzero mod s. Check both h and d cancel.
    assert all(n%2==0 for n in Counter(map(abs,args)).values())
    assert sum(a<0 for a in args)%2==0
    fractions=[Fraction(t,j) for j in V for t in (6,3)]
    return sum(j!=12 for j in D)%2, [q for q,n in Counter(fractions).items() if n%2]

def bit(q,k):
    # The least residue of n/d is (n+w*s)/d. Its parity depends only
    # on k=s mod 2d. The inverse below exists since gcd(s,d)=1.
    n,d=q.numerator,q.denominator
    w=(-n*pow(k,-1,d))%d
    assert (n+w*k)%d==0
    return ((n+w*k)//d)%2

def check():
    eq=[combination(*pair) for pair in CERT]
    M=lcm(4,*(2*q.denominator for _,qs in eq for q in qs))
    assert M==1440
    live=[k for k in range(1,M,4) if gcd(k,M)==1]
    counts=[len(live)]
    for constant,qs in eq:
        live=[k for k in live if sum(bit(q,k) for q in qs)%2==constant]
        counts.append(len(live))
    assert not live
    print('Remaining residue classes modulo',M,counts)

def small():
    from pair_span import system,prime
    tested=[]
    for s in range(5,133,2):
        if not prime(s):
            continue
        U,R,C,T=system(3,s)
        m=3*s
        for a in [m//4,m-1-m//4]:
            pivots={}
            bad=0
            for (d,u),v in zip(R,T):
                b=sum(((((u-1)*j+a)//d+u*j//d+j//d+a//d)%2)<<j for j in U)
                while b and b.bit_length() in pivots:
                    t,w=pivots[b.bit_length()]
                    b^=t
                    v^=w
                if b:
                    pivots[b.bit_length()]=b,v
                else:
                    bad|=v
            assert bad==(1<<len(C))-1,(s,a)
        tested.append(s)
    print('Direct checks at both cutoffs:',len(tested),'primes from',min(tested),'to',max(tested))

if __name__=='__main__':
    check()
    small()
