from audit_one_unit import mul, divmod2, u, E, g, h, L, R, Z, Q, eq
import math
a,b=0x5144,0x1501151
eq((L+g)*R+h*Z,Q(a,b)*E[1]*E[5]*E[7]*E[11])
def invmod(a,b):
 v,w=1,0
 while b:
  q,r=divmod2(a,b)
  a,b=b,r;v,w=w,v^mul(w,q)
 assert a==1
 return v
E,F=0,2
psi=1
out={}
for i in range(1,4621):
 psi^=F
 p=2*i+1
 if math.gcd(p,9240)==1:
  v=mul(a,mul(invmod(psi,b),(psi&0xaaaaaa)>>1))
  out[p%9240]=divmod2(v,b)[1]>>(b.bit_length()-2)
 E,F=F,divmod2((F<<1)^E,b)[1]
assert (E,F,psi,len(out),sum(out.values()))==(0,2,1,1920,960)
print(E,F,psi,len(out),sum(out.values()))
for k in range(1,9241):
 if 9240%k==0 and len(set((p%k,v) for p,v in out.items()))==len(set(p%k for p in out)):
  assert k==385 and len(set(p%k for p,v in out.items() if v))==120
  print(k,sorted(set(p%k for p,v in out.items() if v)));break
