import sympy as s
from collections import Counter,defaultdict
import sys
def coll(n):
    # for each primitive nth root of unity r, d_j=6+r^j+r^-j
    cols=[0]*((n-1)//2)
    z=0
    for t in range(1,5000):
        p=2*n*t+1
        if p<=2 or not s.isprime(p):continue
        g=pow(s.primitive_root(p),2*t,p);h=pow(g,-1,p)
        x=y=1
        bits=[]
        for _ in cols:
            x,y=x*g%p,y*h%p
            b=pow((6+x+y)%p,p//2,p)
            if not b:break
            bits.append(b==1)
        if len(bits)!=len(cols):continue
        cols=[2*c+b for c,b in zip(cols,bits)]
        z+=1
        if len(set(cols))==len(cols):return []
        if z>=32:break
    counts=Counter(cols)
    return [tuple(str(s.Rational(i,n)) for i,c in enumerate(cols,1) if c==k) for k,h in counts.items() if h>1]
if __name__=='__main__':
  prior={}
  for n in range(2,int(sys.argv[1])+1):
    if n%14==0 or n%30==0:continue
    for row in coll(n):
        if len(row)>2:
            assert n%2 and row in [('1/7','2/7','3/7'),('1/7','2/7','1/3','3/7')]
        if row not in prior:print(n,row,flush=True);prior[row]=n
  print('checked through n =',n)
