"""Independent finite certificates for m=3s at the quarter cutoff.
First check six identities between the original floors as step functions
on two circles. Then check the exceptional inverse bits by residue classes.
"""
from fractions import Fraction as F
from math import gcd, lcm
from pair_span import prime

# i:k denotes the upper row with u mod 3 = i and u mod s = k.
# 0:k means the lower row at modulus s.
certificates = """
0:1/3 1:-1/2 2:1/2 0:1/2 1:-1 1:3/2 2:3/2 0:3/2 1:-2 0:8/3 1:-4 1:4
0:1/6 0:1/4 1:-1/2 1:1/2 2:1/2 0:1/2 0:-2/3 0:2/3 1:3/4 2:3/4 0:3/4 1:-1 2:-1 0:-1 1:-5/4 2:5/4 1:-3/2 2:3/2 0:3/2 1:2 2:-3 2:3 1:-4 1:5 2:5 0:5 0:20/3 1:-16
2:-1/4 1:1/4 0:1/4 2:1/2 0:2/3 1:3/4 2:3/4 1:-5/4 2:5/4 1:3/2 2:3/2 1:2 1:9/4 2:9/4 0:9/4 1:5/2 0:3 1:-5
1:-1/4 2:1/4 0:5/12 1:1/2 0:7/12 1:-3/4 2:3/4 0:5/6 1:-1 0:7/6 1:5/4 2:5/4 0:5/4 1:3/2 0:5/3 1:7/4 2:7/4 0:7/4 0:7/3 1:-3
1:-1/4 2:1/4 0:1/4 0:1/3 1:-1/2 0:7/12 1:3/4 2:3/4 0:3/4 0:5/6 1:-1 1:-5/4 2:5/4 1:3/2 0:3/2 0:5/3 1:7/4 2:7/4 0:7/4 1:3
0:1/6 1:-1/4 2:1/4 0:1/4 1:-1/2 2:-1/2 2:1/2 0:1/2 0:7/12 0:2/3 1:3/4 2:3/4 0:3/4 1:-5/4 2:5/4 1:-3/2 1:3/2 2:3/2 0:3/2 1:7/4 2:7/4 0:7/4 1:2 1:5/2 2:5/2 0:5/2 0:10/3 1:-6
"""
def read(line):
    return [(int(i),F(k)) for i,k in (v.split(':') for v in line.split())]

def terms(i,k,x):
    # j=36y+sx, t=y/s. Replace the quarter cutoff by its exact rational
    # value inside each floor. The three terms have arguments w*t+z.
    if i:
        return [(12*(k-1),F((i-1)*x,3)+F(1,4)),(12*k,F(i*x,3)),(12,F(x,3))]
    return [(36*(k-1),F(3,4)),(36*k,F(0)),(36,F(0))]

def floors(rows):
    for x in [1,2]:
        jumps=set()
        parity=0
        for i,k in rows:
            for w,z in terms(i,k,x):
                assert int(w)==w and abs(w)<=720 and 12%z.denominator==0
                w=int(w)
                parity^=int(z//1-(w<0 and not z%1))%2
                for j in range(abs(w)):
                    point=((j-z)/w)%1
                    if point:
                        jumps^={point}
        assert parity==0 and not jumps

def rhs(i,k,s,e):
    def H(n,v):return int(2*(n%v)>v)
    v=k.denominator*pow(k.numerator,-1,s)%s
    if not i:
        d=pow(3,-1,s)
        return H(d*v,s)^H(d,s)
    w=v+s*((i-v)*pow(s,-1,3)%3)
    return H(e*(w-1),3)^H(e*(w-1),s)^H(e*(w-1),3*s)

def periodic():
    groups=[read(t) for t in certificates.strip().splitlines()]
    L=lcm(4,*(6*abs(k.numerator) for rows in groups for i,k in rows))
    assert L==30240
    for rows in groups:
        floors(rows)
        for i,k in rows:
            assert k and abs(k.numerator)+k.denominator<50
    for e in (1,-1):
        left=[v for v in range(1,L,4) if gcd(v,L)==1]
        counts=[len(left)]
        for rows in groups:
            left=[v for v in left if sum(rhs(i,k,v+L,e) for i,k in rows)%2==0]
            counts.append(len(left))
        assert not left
        print('orientation',e,'surviving classes modulo',L,counts)

def direct(s,e):
    m=3*s
    a=m//4
    def entry(d,u,j):
        return (((u-1)*j+a)//d+u*j//d+j//d+a//d)%2
    def H(v,d):return int(2*(v%d)>d)
    def target(d,u):
        if d!=m:
            return H(pow(m//d*u,-1,d),d)^H(pow(m//d,-1,d),d)
        return sum(H(e*(pow(u,-1,v)-1),v) for v in (3,s,m))%2
    U=[j for j in range(m) if gcd(j,m)==1]
    B={}
    for d in (3,s,m):
        for u in range(2,d):
            if gcd(u,d)!=1:continue
            r=sum(entry(d,u,j)<<j for j in U)
            t=target(d,u)
            while r and r.bit_length() in B:
                b,z=B[r.bit_length()]
                r^=b
                t^=z
            if r:B[r.bit_length()]=r,t
            elif t:return True
    return False

if __name__=='__main__':
    periodic()
    # The slope factors divide 36 times a numerator smaller than 100.
    assert all(direct(s,e) for s in range(5,101,4) if prime(s) for e in (1,-1))
    print('Direct small-prime checks passed')
