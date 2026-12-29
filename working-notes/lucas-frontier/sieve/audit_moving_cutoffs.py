"""Exact checks of the jump construction and of small moving-cutoff systems."""
from math import gcd,lcm
from fractions import Fraction
from itertools import combinations


def units(m):
    return [i for i in range(m) if gcd(i,m)==1]


def squarefree(m):
    return all(m%(p*p) for p in range(2,int(m**0.5)+1))


def jump_checks():
    cases=0
    for D in range(1,42,2):
        if not squarefree(D):continue
        for R in range(3,31):
            M=lcm(D,R)
            for b in range(1,(R+1)//2):
                if gcd(b,R)!=1:continue
                x=Fraction(b,R)
                for a in units(D):
                    c=Fraction(a,D)
                    t=next(t for t in units(D)
                           if (t*c+x).denominator==M and (t*c+2*x).denominator!=D)
                    d=6
                    z=next((k-t*c-x)/d for k in range(d)
                           if ((k-t*c-x)/d).denominator==M*d)
                    assert all((j*z).denominator>M for j in range(1,d))
                    assert (-d*z+x).denominator!=D
                    cases+=1
    print("maximal-slope jumps checked",cases)


def small_checks():
    cases=survive=largest=0
    for m in range(5,180,2):
        if not squarefree(m):continue
        G=[j for j in units(m) if j<=m//2]
        full=(1<<len(G))-1
        profiles=[0]*len(G)
        for k in G[:-1]:
            for i,a in enumerate(G):
                b=(k*pow(a,-1,m))%m
                profiles[i]|=1<<G.index(min(b,m-b))
            words=set(profiles)
            fail=(len(words)<len(G) or any((full^u) in words for u in words)
                  or any((u^v) in words or (u^v^full) in words for u,v in combinations(words,2)))
            cases+=1
            if fail:
                survive+=1
                largest=m
    print("odd squarefree cutoffs with at most three translates",cases)
    print("cutoffs admitting constant parity",survive)
    print("largest exceptional modulus in this scan",largest)
    bad=0
    for m in range(9,500,18):
        a=[1,1+m//3,1+2*m//3]
        assert len({min(i,m-i) for i in a})==3 and all(gcd(i,m)==1 for i in a)
        for j in units(m):
            assert sum(3*min((j*i)%m,(-j*i)%m)<m for i in a)==2
        bad+=1
    print("multiple-of-nine examples with a three-term relation",bad)


if __name__=='__main__':
    jump_checks()
    small_checks()
