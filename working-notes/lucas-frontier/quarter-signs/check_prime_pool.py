"""Generate and verify a finite certificate for a common prime set over 99.5%."""
from math import gcd
from check_local_words import bit, prime

M=729
N=243
COUNT=256
UNITS=[a for a in range(1,M//2+1) if gcd(a,M)==1]
assert len(UNITS)==N


def testers():
    # l splits 2 and -1. Take the first successful order-M ratio for
    # which 16(s+1)^2 = lambda s is solvable, so P=4(s+1), Q=s is allowed.
    for j in range(1,100000):
        l=8*M*j+1
        if not prime(l):
            continue
        for a in range(2,100):
            g=pow(a,(l-1)//M,l)
            if pow(g,M//3,l)==1:
                continue
            lam=(2+g+pow(g,-1,l))%l
            disc=lam*(lam-64)%l
            if disc and bit(disc,l)==0:
                yield l,g
                break


def reduce_vec(v,basis):
    while v and v.bit_length() in basis:
        v^=basis[v.bit_length()]
    return v


def basis_of(vectors):
    basis={}
    for v in vectors:
        t=reduce_vec(v,basis)
        if t:
            basis[t.bit_length()]=t
    return basis


def verify(data):
    assert len(data)==COUNT and len({l for l,g in data})==COUNT
    rows=[]
    for l,g in data:
        assert prime(l) and l%(8*M)==1
        assert pow(g,M,l)==1 and pow(g,M//3,l)!=1
        lam=(2+g+pow(g,-1,l))%l
        assert pow(lam*(lam-64),(l-1)//2,l)==1
        assert bit(2,l)==0 and bit(-1,l)==0
        w=[bit(1-pow(g,a,l),l) for a in UNITS]
        rows.append(sum((u^w[0])<<i for i,u in enumerate(w[1:])))
    columns=[sum(((row>>i)&1)<<j for j,row in enumerate(rows)) for i in range(N-1)]
    image=basis_of(columns)
    assert len(image)==len(basis_of(rows))==N-1
    print('Testers',COUNT,'last prime',data[-1][0],'rank',len(image))
    print('First four pairs',data[:4])
    print('Allowed prime density', (1-1/N)*(1-(2**len(image)-1)/2**COUNT))
    for q in (2,5,7,11,13,1033):
        assert prime(q) and q%M not in (0,1,M-1) and M%q!=0
        bits=sum(bit(q,l)<<j for j,(l,_) in enumerate(data))
        assert not bits or reduce_vec(bits,image)
        print('Included',q,'character weight',bits.bit_count())
    return image


def sqrt_mod(x,l):
    # Tonelli-Shanks for these prime moduli.
    assert pow(x,(l-1)//2,l)==1
    u,m=l-1,0
    while u%2==0:
        u//=2
        m+=1
    z=next(v for v in range(2,l) if bit(v,l))
    c,t,r=pow(z,u,l),pow(x,u,l),pow(x,(u+1)//2,l)
    while t!=1:
        i=next(i for i in range(1,m) if pow(t,2**i,l)==1)
        b=pow(c,2**(m-i-1),l)
        m,c,t,r=i,b*b%l,t*b*b%l,r*b%l
    assert r*r%l==x%l
    return r


def progression(data):
    assert prime(4133) and 4133==4*1033+1
    Q,D=4133,2*4133**2
    for l,g in data:
        lam=(2+g+pow(g,-1,l))%l
        root=sqrt_mod(lam*(lam-64)%l,l)
        s=min((lam-32+sign*root)*pow(32,-1,l)%l for sign in (-1,1))
        Q+=D*((s-Q)*pow(D,-1,l)%l)
        D*=l
    P=4*(Q+1)
    assert 0<Q<D and Q%2 and Q%(4133**2)==4133 and gcd(P,Q)==1
    assert all((P*P*g-Q*(1+g)**2)%l==0 and Q%l for l,g in data)
    # At 1033 the homogeneous factor is U_1033. Check it by recurrence
    # and compare the actual sign vector with the word column.
    signal=[]
    for l,g in data:
        a,b=0,1
        for _ in range(1033):
            a,b=b,(P*b-Q*a)%l
        observed=bit(a,l)
        assert observed==bit(1-g,l)^bit(1-pow(g,1033,l),l)
        signal.append(observed)
    assert any(signal) and signal!=[bit(1033,l) for l,g in data]
    print('Actual sign weight at index 1033',sum(signal))
    print('First coefficient progression Q0 + jD, P=4(Q+1)')
    print('Q0',Q)
    print('D',D)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    stream=testers()
    data=[next(stream) for _ in range(COUNT)]
    verify(data)
    progression(data)
