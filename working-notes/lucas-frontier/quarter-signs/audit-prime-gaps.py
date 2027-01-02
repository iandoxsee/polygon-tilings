"""Projected circular digits from the odd powers expansion of 1/(1+z)."""
from math import isqrt

def deficit(p,h):
    assert all(p%j for j in range(2,isqrt(p)+1))
    d=p//2
    assert h%2 and d%h==0
    # In F_2[z]/Phi_p the monomials z,...,z^(p-1) are a basis.
    # Take the order-h subgroup in the full multiplicative group.
    H=[j for j in range(1,p) if pow(j,h,p)==1]
    assert len(H)==h
    def inverse(j):
        return sum(1<<((j*i)%p) for i in range(1,p,2))
    pivot={}
    for j in range(1,d+1):
        x=inverse(j)
        for g in H:
            x^=inverse(j*g)
        while x:
            k=x.bit_length()
            if k not in pivot:
                pivot[k]=x
                break
            x^=pivot[k]
    return d-d//h-len(pivot)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions')
    for p,h,gap in [(827,7,6),(827,59,0),(941,5,8),(941,47,0),(937,3,0),(937,39,0)]:
        actual=deficit(p,h)
        print(p,h,actual)
        assert actual==gap
