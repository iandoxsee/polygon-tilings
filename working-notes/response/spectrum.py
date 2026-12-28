"""Mode and mask tests for column response at different wavelengths."""
from math import pi, sin, cos, log, sqrt, acos, atanh, exp
from functools import lru_cache
from boundary import modes
from collections import defaultdict


def strip(k,x,q):
    # Return vertical and horizontal information densities for a unit RMS wave.
    a = cos(q/2) if q!=pi else 0
    h = sum(1/(sqrt(1+(x*c)**2)) * x*c/(a*a+(x*c)**2)
            for c in modes(k,False))/k
    return a*a*h,h


def bulk(x,q):
    if q==pi:
        return 0.
    if q==0:
        return x/(pi*(1+x*x))
    a,b=cos(q/2),sin(q/2)
    return a*a*atanh(b*x/sqrt(a*a+x*x))/(pi*b*sqrt(a*a+x*x))


def optimum(q):
    assert 0 <= q < pi
    if q==0:
        return 1
    a,b=cos(q/2),sin(q/2)
    lo,hi=0,b
    for _ in range(60):
        u=(lo+hi)/2
        if u*atanh(u)<(b*b-u*u)/(1-u*u):
            lo=u
        else:
            hi=u
    return a*u/sqrt(b*b-u*u)


def staggered(k,x):
    c=0.5772156649015329+(2*log(2) if k%2==0 else 0)
    return (k+1)/(k*pi*x)*(log(2*(k+1)/(pi*sqrt(1+x*x)))+c)


def update(z,a,b,t,w):
    return w*z, w*(a+t*z), w*(b+2*t*a+t*t*z)


def exact(k,l,x,vc,hc):
    @lru_cache(None)
    def moves(used):
        if used==(1<<k)-1:
            return [(0,0)]
        a=(used+1)&~used
        out=[(m|a,v) for m,v in moves(used|a)]
        if 2*a<1<<k and not used & (2*a):
            out.extend((m,d+1) for m,d in moves(used|a|2*a))
        return out
    states={0:(1,0,0)}
    for i in range(l):
        new=defaultdict(lambda:[0,0,0])
        for mask,row in states.items():
            for m,v in moves(mask):
                t=vc[i]*v+hc[i]*m.bit_count()
                z,a,b=update(*row,t,x**v)
                s=new[m]
                s[0]+=z
                s[1]+=a
                s[2]+=b
        states=new
    z,a,b=states[0]
    return (b*z-a*a)/(z*z)


def independent(k,l,x,vc,hc):
    var=0
    for c in modes(k,False):
        prev,cur=(0,0,0),(1,0,0)
        for j in range(l):
            one=update(*cur,vc[j],2*c*x)
            two=update(*prev,2*hc[j-1],1)
            prev,cur=cur,tuple(a+b for a,b in zip(one,two))
        z,a,b=cur
        var+=(z*b-a*a)/(z*z)
    return var


if __name__=='__main__':
    assert __debug__
    checked=0
    for k in (2,3,4,5,6,7,8):
        for x in (1,2):
            for l in (4,10,24):
                alt=[(-1)**j for j in range(l)]
                zero=[0]*l
                quarter=[(1,1,-1,-1)[j%4] for j in range(l)]
                for vc,hc in [(alt,zero),(zero,alt),(quarter,zero),(quarter,alt)]:
                    a=exact(k,l,x,vc,hc)
                    b=independent(k,l,x,vc,hc)
                    assert abs(a-b)<1e-8
                    if vc==alt:
                        assert a==0
                    checked+=1
    print(checked,'finite variances verified')
    print('k=6, x=1       V quarter-wave   H alternating')
    for l in (20,100,400):
        alt=[(-1)**j for j in range(l)]
        zero=[0]*l
        quarter=[(1,1,-1,-1)[j%4] for j in range(l)]
        print(f'{l:6} {exact(6,l,1,quarter,zero)/(6*l):20.9f} {exact(6,l,1,zero,alt)/(6*l):15.9f}')
    print(f' limit {strip(6,1,pi/2)[0]:19.9f} {strip(6,1,pi)[1]:15.9f}')
    print('q/pi   optimum x     V bulk peak   V at x=1')
    for f in (0,1/4,1/2,3/4,0.9,0.99):
        q=pi*f
        x=optimum(q)
        p=bulk(x,q)
        assert p>max(bulk(x*r,q) for r in [0.99,1.01])
        assert abs(p-strip(30000,x,q)[0])<2e-5
        print(f'{f:.3f}  {x:11.7f} {p:13.8f} {bulk(1,q):12.8f}')
    print('k    H alternating   predicted    error')
    for k in (10,11,100,101,1000,1001,10000,10001):
        h=strip(k,1,pi)[1]
        print(f'{k:5} {h:13.8f} {staggered(k,1):12.8f} {h-staggered(k,1):12.4g}')
