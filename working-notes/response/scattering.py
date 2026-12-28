"""Check centered amplitudes on finite boards using direct tiling enumeration."""
from cmath import exp
from math import pi,cos
from quantum import tilings
from spectrum import strip,bulk


def amplitude(k,l,h,v,q,r):
    # Integer lattice sites, horizontal centers shifted by half a column.
    def points(mask,dc,dr):
        s=0j
        while mask:
            a=mask&-mask
            row,col=divmod(a.bit_length()-1,l)
            s+=exp(1j*(q*(col+dc)+r*(row+dr)))
            mask-=a
        return s
    return points(h,0.5,0),points(v,0,0.5)


if __name__=='__main__':
    assert __debug__
    for k,l in [(3,6),(4,5),(6,6)]:
        boards=tilings(k,l)
        for q in [0.4,pi/2,2.6]:
            for r in [q,-q,0.,0.7]:
                sites=sum(exp(1j*(q*j+r*i)) for i in range(k) for j in range(l))
                base=None
                for h,v in boards:
                    H,V=amplitude(k,l,h,v,q,r)
                    assert abs(2*cos(q/2)*H+2*cos(r/2)*V-sites)<1e-10
                    if base is None:
                        base=(H,V)
                    dH,dV=H-base[0],V-base[1]
                    if r==q or r==-q:
                        assert abs(dV+dH)<1e-10
                    if r==0:
                        assert abs(dV+dH-(1-cos(q/2))*dH)<1e-10
        print(k,l,len(boards),"tilings pass all 12 wavevector tests")
    print("q     axis intensity / q^4     limit at x=1")
    for q in (0.4,0.2,0.1,0.05,0.01):
        c=cos(q/2)
        print(f"{q:4} {(1-c)**2*bulk(1,q)/(q**4*c*c):18.10f} {1/(128*pi):18.10f}")
