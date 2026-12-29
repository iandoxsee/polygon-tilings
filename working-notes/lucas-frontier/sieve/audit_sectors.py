"""Check the sector witnesses by direct translated signs. Requires Python >=3.8."""
from sympy import primerange

def rows(q,m,d):
    r=pow(d,-1,q)
    out=[0]
    for j in range(1,q//2+1):
        out.append(out[-1]^((m*r*j//q-r*j//q)&1))
    return out

if __name__=='__main__':
    assert __debug__
    first=second=0
    for q in primerange(5,2000):
        h,s,t=q//2,q//3,q//6
        f={d: rows(q,3,d) for d in (1,2,4)}
        g={2**i: rows(q,9,2**i) for i in range(q.bit_length())}
        for k in range(s+1,h+1):
            if k*9<4*q:
                n=k-s
                a,d=(f,2) if n&1 else (g,n&-n)
                assert a[1][k]^a[1][s]^a[d][k]^a[d][s]
                first+=1
            if (h-k)%2 or t%4 in (1,2):
                # After doubling, multipliers 1,1/2,1/4 become 2,1,1/2.
                if 0 not in f:
                    f[0]=[0]
                    for j in range(1,h+1):
                        f[0].append(f[0][-1]^(q<3*(2*j%q)<2*q))
                assert len({f[d][k]^f[d][t] for d in [0,1,2]})==2
                second+=1
    print('one third, one sixth:',first,second)
