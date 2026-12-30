"""Integer-only checks of the variable gap and the count of visits."""
from math import gcd, isqrt
from random import Random

def div(n):
    return sum(1+(i*i<n) for i in range(1,isqrt(n)+1) if n%i==0)

def cost(f,H):
    return sum(div(H-i*j*f) for i in range(1,H//f+1)
               for j in range(1,(H-1)//(f*i)+1))

def trace(d,L,lam,j,b,sign):
    # Rows encode slope and constant with respect to b.
    v,V=L,0
    s,S=2*j+1,sign*2*d*lam
    if s>L:
        s,S=2*L-s,-S
    visits=0
    while s:
        assert 0<s<v and gcd(v,s)==1 and abs(v*S-s*V)==2*d*lam*L
        assert (s*b+S)%d == s%d
        visits+=int(s%d==0)
        a=(v+s)//(2*s)
        c,C=v-2*a*s,V-2*a*S
        if c<0 or (c==0 and C<0):
            c,C=-c,-C
        v,V,s,S=s,S,c,C
    assert v==1 and S==2*d*lam*L
    return visits,S,(b+V)%(2*S)

def mag(t,q):
    return min(t%q,-t%q)

def bit(a,b,y,M,d,r):
    z=(b-a*y)*pow(M,-1,2*b)
    return int(d*mag(z,2*b)<b*r)

def run():
    rng=Random(3869)
    M=1000000007
    paths=visits=bits=0
    for f in range(1,100,2):
        H=1
        if f>1:
            H=2
            while H<1024 and H%f not in [1,f-1]:
                H*=2
            if H%f not in [1,f-1]:
                continue
        R=cost(f,H)
        for g in [1,2,4,8,16,32]:
            d=g*f
            if d==1 or H*g>4096:
                continue
            W=4*d*g*g*H
            t=1+W*1001
            levels=[(1<<i,1<<i) for i in range(g.bit_length()-1)]
            if f>1:
                levels.append((g*H,g))
            for sign in [1,-1]:
                b=t+(1-sign)*d
                hits=0
                for L,lam in levels:
                    if L==1:
                        continue
                    for j in range(L):
                        row=trace(d,L,lam,j,b,sign)
                        assert row==trace(d,L,lam,j,b+W,sign)
                        paths+=1
                        hits+=row[0]
                assert hits<=4*R,(d,hits,R)
                visits+=hits
                for trial in range(5):
                    r=rng.randrange(1,d,2)
                    while gcd(d,r)>1:
                        r=rng.randrange(1,d,2)
                    y=2*rng.randrange(50000)+1
                    z=0
                    for L,lam in levels:
                        for j in range(L):
                            a=2*d if L==1 else (2*j+1)*b+sign*2*d*lam
                            z^=bit(a,L*b,y,M,d,r)
                    # Last step uses the complementary bit plus one.
                    assert z^1==bit(b+sign*2*d,b,y,M,d,r),(d,r,y)
                    bits+=1
    print("Paths, visits to multiples, reconstructed bits:",paths,visits,bits)

if __name__=="__main__":
    run()
