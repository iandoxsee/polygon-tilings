"""Check the search output using independent signed norms, prime lists and factorization."""
from pathlib import Path
from runpy import run_path
from subprocess import check_output
from math import prod, factorial
from sympy import primerange, primitive_root, factorint
from sys import argv

# Share only the search and its multiplication table input. The proof
# checks the output vectors directly, without assuming that table is right.
data=run_path(str(Path(__file__).with_name('period-proof.py')))['data']

def check(p,d):
    B=factorial(d)*p**((d-1)//2)//d**d
    powers={pow(a,d,p) for a in range(1,p)}
    high={l for l in primerange(501,B+1) if l%p in powers}
    table=data(p,d)[0]
    search=[p,d]+[v for mat in table for row in mat for v in row]+sorted(high)
    raw=check_output([argv[1] if len(argv)>1 else '/tmp/period-search'],
                     input=' '.join(map(str,search)),text=True)
    certs=[list(map(int,row.split())) for row in raw.splitlines()]
    bound=((p-1)*max(abs(a) for _,*x in certs for a in x))**d
    mod=1
    aux=[]
    for l in primerange(500000):
        if l%p!=1:continue
        z=pow(int(primitive_root(l)),(l-1)//p,l)
        v=[sum(pow(z,pow(2,j,p),l) for j in range(i,p-1,d))%l for i in range(d)]
        aux.append((l,v,mod,pow(mod,-1,l)))
        mod*=l
        if mod>2*bound:break
    assert mod>2*bound
    for q,*x in certs:
        high.remove(q)
        assert len(x)==d
        n=0
        for l,v,m,inv in aux:
            a=prod(sum(t*v[(i+j)%d] for i,t in enumerate(x))%l for j in range(d))
            n+=m*((a-n)*inv%l)
        n=min(n,mod-n)
        assert n and n%q==0 and all(t<q for t in factorint(n//q))
    assert not high
    print(p,'strict descents by CRT',len(certs),'modulus bits',mod.bit_length(),flush=True)
if __name__=='__main__':
    assert __debug__
    check(941,5)
    check(827,7)
