"""Exact finite checks of antipodal.md and add-prime.md. No dependencies."""
from itertools import product
from math import gcd, prod
from check_pair_detect import ch, prime, terms


def v2(a):
    assert a>0
    return (a & -a).bit_length()-1


def rank(P,Q,l):
    x,y=0,1
    for r in range(1,l+2):
        x,y=y,(P*y-Q*x)%l
        if not x: return r
    raise AssertionError


def shifts(f, xs, a):
    vals=[a]
    for x in xs: vals += [x*t for t in vals]
    return prod(f(t) for t in vals)


def score(f,xs,es):
    return shifts(f,xs,prod(x**(e-1) for x,e in zip(xs,es)))


def test():
    ranks=rotations=stable=cubes=extend=0
    odd=set()
    inert=set()
    example=None
    for P,Q in ((1,2),(1,3),(2,5),(2,3),(3,4),(1,-1),(56,15),(5,1),(8,9)):
        for l in range(7,900,4):
            if not prime(l) or Q*(P*P-4*Q)%l==0: continue
            r=rank(P,Q,l)
            k=v2(r)
            d=r>>k
            if k>=4 and ch(P*P-4*Q,l)==-1:
                # The inert prime is retained even if Q is a square locally.
                for c in range(min(k-2,5)):
                    D=r>>max(0,c-1)
                    v=v2(D)
                    assert v>=4
                    z=next(i for i in range(5,2*D,2**(v+1)) if (i-1)%d==0)
                    assert pow(z,2**(v-2),2*D)==1+D
                    F=terms(P,Q,4*r+1,l)
                    def local(a):
                        j=(a%(2*D))<<max(c-1,0)
                        return ch(F[j] if not c else 2*F[j+1]-P*F[j],l)
                    for a in range(1,2*D,2):
                        assert local(a)==-local(a+D)!=0
                        rotations+=1
                    for h in (1,2,4):
                        b=pow(z,2**(v-2)//h,2*D)
                        assert shifts(local,[b]*h,3)==-1
                        stable+=1
                    inert.add((c,ch(Q,l)))
            if not (prime(d) and d%4==1 and d<130 and k<=4): continue
            ranks+=1
            odd.add(k)
            F=terms(P,Q,8*r+1,l)
            def f(a):
                j=(a%(4*d))<<max(0,k-1)
                return ch(F[j] if not k else 2*F[j+1]-P*F[j],l)
            vals=[a for a in range(1,4*d,2) if a%d]
            for a in vals:
                assert f(a)==-f(2*d-a)!=0
                j=a<<max(k-1,0)
                j+= (4*d)<<max(k-1,0)
                assert f(a)==ch(F[j] if not k else 2*F[j+1]-P*F[j],l)
                rotations+=1
            u=v2(d-1)
            z=next(a for a in vals if a%4==1 and pow(a,2**(u-1),4*d)==2*d-1)
            for s in range(1,min(5,2**(u-1))+1):
                w=[2**(u-1)]
                while len(w)<s:
                    v=max(w)
                    w.remove(v)
                    w.extend([v//2,v//2])
                bs=[pow(z,t,4*d) for t in w]
                for a in vals:
                    assert shifts(f,bs,a)==-1
                    stable+=1
                # Sum over all 2^s replacements for each pattern, in sign form.
                for j in range(1,4):
                    xs=[vals[(i+j*3)%len(vals)] for i in range(s)]
                    es=[j+2*i for i in range(s)]
                    assert prod(score(f,ys,es) for ys in product(*[(x,x*b) for x,b in zip(xs,bs)]))==-1
                    cubes+=1
            # Keep old primes fixed, of full two-part, in all four lifting cases.
            old=[t for t in (3,5,7,11,13,17,19,23) if ch(t,d)==-1]
            for s in range(1,min(len(old),2**(u-1)-1,4)+1):
                for e in range(1,7):
                    if e>1 and gcd((d-1)>>u,e*(e-1))!=1: continue
                    for b in (1,3):
                        x=next((a for a in vals if a%4==b and
                                score(f,old[:s]+[a],list(range(2,s+2))+[e])==-1),None)
                        assert x is not None
                        extend+=1
                        if s>=3 and example is None and k>0:
                            example=P,Q,k,d,l,old[:s],e,x
    assert {0,1,2}.issubset(odd) and (0,1) in inert and example
    print("Odd-conductor tests",ranks,"powers of 2",sorted(odd))
    print("Inert tests (c, Q symbol)",sorted(inert))
    print("Half-turn checks",rotations,"arbitrary starts",stable,"cube sums",cubes,"extensions",extend)
    print("Extension P,Q,c,d,l,old primes,new exponent,residue mod 4d",example)


if __name__=="__main__":
    assert __debug__
    test()


def worked_example():
    # Independent matrix recurrence at the 32 divisors in Möbius inversion.
    l=179
    def U(n):
        # x^2=x-2, extract the coefficient of x
        a,b=1,0
        for j in bin(n)[2:]:
            a,b=(a*a-2*b*b)%l,(2*a*b+b*b)%l
            if j=='1':
                a,b=-2*b%l,(a+b)%l
        return a
    p=3209
    assert prime(p) and p%356==5 and ch(p,l)==ch(-7,p)
    n=2*3**2*7**3*13**4*p
    ps=[2,3,7,13,p]
    C=1
    for flags in product((0,1),repeat=len(ps)):
        u=U(n//prod(r**j for r,j in zip(ps,flags)))
        assert u
        C=C*pow(u,(-1)**sum(flags),l)%l
    assert ch(C,l)==-1
    print('Worked example index',n,'C residue',C,'mod',l,'sign',ch(C,l))


if __name__=="__main__":
    worked_example()
