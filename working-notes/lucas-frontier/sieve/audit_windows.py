"""Independent matrix and orbit checks. Requires SymPy."""
from math import gcd
from sympy import jacobi_symbol,primitive_root
from prime_window import data,bgcd


def rank(rows):
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v
                break
            v^=piv[i]
    return len(piv)


def matrix(m):
    g=int(primitive_root(m))
    if g%2==0:g+=m
    places=[i for i in range(1,m//2+1) if gcd(i,m)==1]
    rows=[]
    for x in places:
        v=sum((((x*y*g)//m+(x*y)//m)%2)<<j for j,y in enumerate(places))
        assert v.bit_count()%2
        rows.append(v)
    if m==197:
        assert rank(rows)==len(rows)-3
        for x in places:
            mask=0
            for i in (5,7,11):
                y=min(x*i%m,-x*i%m)
                mask^=1<<places.index(y)
            assert rank(rows+[mask])==rank(rows)
    return len(rows)-rank(rows)


def dimensions(q):
    n=q*(q-1)//2
    a=matrix(q)
    b=matrix(q*q)
    G,_=data(q)
    m=q*q
    g=int(primitive_root(m))
    if g%2==0:g+=m
    J=sum(((g*pow(g,i,m)//m)%2)<<i for i in range(n))
    H=bgcd(J,(1<<n)+1)
    factor=((1<<n)-1)//((1<<(n//q))-1)
    assert G.bit_length()-1==a and H.bit_length()-1==b
    assert bgcd(H,factor).bit_length()-1==b-a
    return a,b-a


def orbits(q,a):
    # Update the projection at each cutoff. Check each nonempty fiber
    # for a nonconstant pattern and enough independent shifts.
    m=q*q
    B=[0]*m
    mask=(1<<q)-1
    checked=0
    for k in range(1,a*m):
        if gcd(k,a*q)>1:continue
        B[k%m]^=1
        B[-k%m]^=1
        y=min(k%q,(-k)%q)
        v=sum(B[y+i*q]<<i for i in range(q))
        if not v:continue
        assert v!=mask
        w=v^(((v<<a)|(v>>(q-a)))&mask)
        d=(q+2)//3-a
        assert rank([((w<<i)|(w>>(q-i)))&mask for i in range(d+1)])==d+1
        checked+=1
    return checked


def previous(q,a,k):
    f=sum(5*j//q+j//q for j in range(1,k+1) if gcd(j,a*q)==1)%2
    local=int(int(jacobi_symbol(5,q))<0)
    assert f!=local
    print('example',q,'real',f,'local',local)


if __name__=='__main__':
    previous(37,3,4661)
    previous(241,11,33281)
    for q in (17,19,37,41,53):
        print('q',q,'deficiency at q and increment',dimensions(q))
    assert matrix(197)==3
    print('q 197, all translates of the three-position indicator in span')
    print('nonzero updated fibers',sum(orbits(q,a) for q,a in
         [(17,3),(19,3),(37,3),(37,6),(53,3),(101,5)]))
