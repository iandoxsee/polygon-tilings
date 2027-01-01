"""Finite checks for line-doubling.md, with independent parameter enumeration."""
from math import gcd, prod, isqrt
from check_transfer import primes
from check_combined_lines import chi, prime
from check_unified import phi


def check():
    rows=tests=0
    branches=set()
    least=1
    for l in (1009,2017,4001):
        assert prime(l)
        T=range(1,l)
        for a,b,c,d in [(4,4,1,0),(2,3,5,7),(1,0,2,-2),(1,0,2,-1),
                        (1,0,2,-3),(1,0,1,-1)]:
            D=a*d-b*c
            J=2*c*c+4*a*D
            assert a*c*D%l
            # Collect traces and compute every root ratio using the actual roots.
            sq={t*t%l:t for t in T}
            ratios={}
            for x in range(l):
                P,Q=(a*x+b)%l,(c*x+d)%l
                disc=(P*P-4*Q)%l
                if P*Q and disc in sq:
                    t=(P+sq[disc])*pow(P-sq[disc],-1,l)%l
                    for r in (t,pow(t,-1,l)):
                        ratios.setdefault(r,set()).add(x)
            H=[chi(c*c*(t*t+1)+J*t,l) for t in range(l)]
            for t in range(2,l-1):
                assert len(ratios.get(t,()))==1+H[t]
                rows+=1
            for n in (31,35,42,60,2**120,3**81,2*3**60,5**100,2**61*3**12,6*3**25):
                R=prod(primes(n))
                w=n//R
                g=gcd(w,l-1)
                for e in (1,-R,next(t for t in T if chi(t,l)==-1)):
                    W=[chi(e*phi(R,pow(t,w,l),l),l) for t in range(l)]
                    Wg=[chi(e*phi(R,pow(t,g,l),l),l) for t in T]
                    assert sorted(W[1:])==sorted(Wg)
                    if w%2:
                        eps=1 if R%2 else -1
                        for t in T:
                            val=W[eps*t%l]*W[-eps*t%l]*W[eps*t*t%l]
                            assert val in (0,chi(e,l))
                        works=(eps*J-c*c)%l!=0
                        branches.add("odd" if works else "cubic exception")
                    else:
                        assert all(W[t]==W[-t] for t in T)
                        works=J%l!=0
                        branches.add("even" if works else "even exception")
                    if g>2:
                        z=next(t for t in T if t!=1 and t!=l-1 and pow(t,g,l)==1)
                        assert all(W[t]==W[t*z%l] for t in T)
                        works=True
                        branches.add("rotation")
                    if works and 10*g*R<=isqrt(l):
                        blocked={x for t,xs in ratios.items() if W[t]==-1 for x in xs}
                        least=min(least,len(blocked)/l)
                        assert len(blocked)>l/100
                        tests+=1
    assert len(branches)==5 and tests
    print("Ratio counts",rows,"branches",sorted(branches))
    print("Small-degree exclusions",tests,"minimum observed fraction",round(least,5))


if __name__=='__main__':
    assert __debug__
    check()
