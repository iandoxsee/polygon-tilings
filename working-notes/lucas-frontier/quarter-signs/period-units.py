"""Evaluate moving S-units at split primes. Run with assertions and Python 3.10+."""

from runpy import run_path
from pathlib import Path

helper=run_path(str(Path(__file__).with_name('period-proof.py')))
primes,data=helper['primes'],helper['data']

generators={941: [(-4, -4, -4, -4, -3),
    (-3, -3, -3, -3, -2),
    (1, 1, 1, 1, 2),
    (5, 5, 5, 5, 7),
    (-3, -3, -3, -2, -2),
    (4, 4, 4, 5, 6),
    (0, 0, 1, 1, 2),
    (-3, -3, -1, -2, -1),
    (0, 1, 0, 1, 2),
    (0, 1, 0, 2, 1),
    (1, 2, 1, 3, 2),
    (5, 6, 5, 7, 7),
    (5, 6, 6, 6, 7),
    (-1, 0, 1, -1, 1),
    (3, 4, 5, 5, 4),
    (-57, -56, -52, -52, -51),
    (25, 27, 25, 28, 25),
    (60, 60, 63, 61, 61),
    (-64, -71, -69, -63, -64),
    (-26, -30, -30, -27, -27)], 827: [(0, 0, 0, 0, 0, 0, 1),
    (2, 2, 2, 2, 2, 2, 3),
    (5, 5, 5, 5, 5, 5, 6),
    (-3, -3, -3, -3, -3, -2, -2),
    (-2, -2, -2, -2, -2, -1, -1),
    (3, 3, 3, 3, 3, 4, 4),
    (4, 4, 4, 4, 4, 5, 5),
    (-3, -3, -3, -3, -3, -2, -1),
    (2, 2, 2, 2, 2, 3, 4),
    (1, 1, 1, 1, 1, 3, 3),
    (-4, -4, -4, -4, -3, -4, -3),
    (-2, -2, -2, -2, -1, -2, -1),
    (1, 1, 1, 1, 2, 1, 2),
    (-1, -1, -1, -1, 0, 1, 0),
    (5, 5, 5, 5, 6, 7, 6),
    (5, 5, 5, 5, 6, 7, 7),
    (-4, -4, -4, -4, -2, -4, -3),
    (3, 3, 3, 4, 3, 3, 4),
    (4, 4, 4, 5, 5, 5, 5)]}

def rotate(v):return v[1:]+v[:1]

def screen(p,r,l,w):
    # A finite z has bit z. Zero at one label is allowed when testing constancy.
    sq=bytearray(l)
    for i in range(1,(l+1)//2):sq[i*i%l]=1
    bits=int.from_bytes(bytes(sum(sq[j+k]<<k for k in range(min(8,l-j)))
                        for j in range(0,l,8)),'little')
    allbits=(1<<l)-1
    eta=[(pow(w,i,l)+pow(w,-i,l))%l for i in (pow(2,j,p) for j in range(p//2))]
    assert len(set(eta))==p//2
    for c in (None,1,-1):
        permitted=allbits
        infinity=True
        for i in range(r):
            pos=neg=permitted
            val=set()
            for a in eta[i::r]:
                b=((bits<<a)&allbits)|(bits>>(l-a))
                if c is not None:
                    assert (c-a)%l
                    v=sq[(c-a)%l]
                    val.add(v)
                    if not v:b=allbits^b^(1<<a)
                pos &= b|(1<<a)
                neg &= allbits^b
                if not (pos|neg) and len(val)==2:break
            permitted=pos|neg
            infinity &= len(val)<=1
        expected=[2,l-2] if c is None else [c%l]
        assert permitted==sum(1<<x for x in expected) and infinity==(c is None)
        for t in expected:
            assert t not in eta
            assert len({sq[((t-a)*(1 if c is None else c-a))%l] for a in eta})==1

def run(p,d,r):
    table,norm,B,P,split,cosets=data(p,d)
    small=[q for q in split if q<=500]
    goal=(len(small)+1)*(d-1)
    aux=[l for l in primes(500000) if l%p==1][:len(small)+10]
    assert len(aux)>len(small)+5 and any(l%4==3 for l in aux)
    vals=[]
    for l in aux:
        w=next(a for a in range(2,l) if pow(a,p,l)==1)
        screen(p,r,l,w)
        vals.append([sum(pow(w,i,l) for i in I)%l for I in cosets])
    def row(x):
        mask=0
        for l,roots in zip(aux,vals):
            y=x
            for _ in range(d):
                t=sum(a*b for a,b in zip(y,roots))%l
                assert t
                mask=2*mask+int(pow(t,l//2,l)==l-1)
                y=rotate(y)
        return mask
    def smooth(n):
        while not n%p:n//=p
        for q in P:
            if q>500:break
            while not n%q:n//=q
        return n==1

    piv={}
    gen=[]
    for x in generators[p]:
        assert len(x)==d
        n=norm(x)
        assert n and smooth(n)
        m=len(piv)
        z=row(x)
        width=(1<<d)-1
        for _ in range(d-1):
            y=sum((((v:=z>>(j*d)&width)>>1|((v&1)<<(d-1)))<<(j*d)) for j in range(len(aux)))
            a=z^y
            while a:
                k=a.bit_length()
                if k in piv:a^=piv[k]
                else:piv[k]=a;break
            z=y
        if m!=len(piv):
            gen.append(x)


    assert len(piv)==goal
    print(p,'period',r,'field degree',d,'moving rank',len(piv),'generators',len(gen),'aux',len(aux),aux,flush=True)

if __name__=='__main__':
    assert __debug__
    for p,d,r in [(941,5,10),(827,7,7)]:run(p,d,r)
