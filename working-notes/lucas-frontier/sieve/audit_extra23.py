"""Independent local check for twice23.gp over the real field of conductor 23.
Ian Doxsee used Astra 6.3 extensively. Run Python 3 with assertions enabled."""
from math import prod
from audit_five_logs import setup, inv, span, local
setup(23)
from audit_five_logs import eta
assert __debug__

def twist(x):
    return -x**9+x**8+10*x**7-6*x**6-34*x**5+9*x**4+44*x**3-18*x-4

a,b,d,e = roots = [eta[i] for i in (1,2,4,9)]
u = prod(map(twist,roots))
r,t,M = u*(a-b)*(e-d),u*(a-d)*(e-b),u*(e-b)*(e-d)
# -1/2 = 4 modulo nine.
for z,k in [(4,88480),(-1,88480),(0,17696),(None,88480)]:
    if z is None:
        x,dx = M,M*(e-a)
    else:
        w = inv(z-e)
        x,dx = M*(z-a)*w,M*(a-e)*w*w
    v,h = local(-r-t,r*t,x,dx,k)
    if z==4:
        L=[v]
        assert len(span(L)) == 3
    assert len(span(L+[v,h])) == 3**(2+(z!=4))
print("Four extra logarithm and derivative tests at 23 passed.")
