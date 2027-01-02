"""Reduce the old census dependency using Profile41, not the residual40 logs.

Run with --low to compile and rerun the small-height test, --quartets to
replay the two quartet implementations and --orbits for the five bridges.
"""
from collections import Counter
from functools import lru_cache
from math import prod, gcd
from pathlib import Path
import subprocess, sys, tempfile
from fractions import Fraction as F
from profile41 import tests, hi
from decimal import Decimal

HERE = Path(__file__).resolve().parent
SIEVE = HERE.parent/'sieve'
sys.path.insert(0, str(SIEVE))
EXTRA = (1110,1190,1230,1290,1330,1410,1430,1610)
ORBIT = {145,183,205,435,615}

@lru_cache(None)
def support(n):
    return frozenset(j for j in range(2,n+1)
                     if n%j==0 and all(j%k for k in range(2,j)))

def profile(n):
    d,c=tests(n)
    ps=sorted(support(n))
    # Negative real ratio at n even uses Phi_(n/2).
    # For n/2 prime, no denominators at all. For composite n/2
    # charge any excess of W log(p1)/4 over W log 2.
    if n%2==0 and len(ps)>2 and ps[1]>16:
        u=prod(p-1 for p in support(c[1]))
        charge=F(2**(len(ps)-1),4*u)*hi(F(ps[1],16))
        result=d[0]>0 and c[0]>charge
    else:
        result=min(d[0],c[0])>0
    if result:
        # Independently evaluate the two displayed inequalities at h=4
        # with exact fractions and fresh logarithm upper bounds.
        def log_up(x):
            return F(0) if x==1 else F(Decimal(x).ln().next_plus())
        m=d[1]
        k=n//m
        assert n==m*k and k>=30
        tail=support(k)
        left=4*(F(119,1000)*k-F(11,k)-1-F(m==1,2))
        right=8+log_up(m//gcd(m,6))+sum(2*(k//q)+log_up(2)/2 for q in tail)
        assert left>right
        m=c[1]
        k=n//m
        assert n==m*k and k>=30 and 30%m==0
        phi=lambda x:prod(p-1 for p in support(x))
        W=2**(len(ps)-1)
        loss=W*log_up(ps[0])
        if n%2==0 and len(ps)>2:
            loss=max(loss,F(W,4)*log_up(ps[1]))
        assert 4*phi(n)-loss-log_up(n)>phi(m)*(F('0.6761')*4*k+F('10.15')*F('9.5'))
    return result

def low(indices):
    source=(HERE/'small41.cpp').read_text()
    assert source.count('if(n<=1000)continue;')==source.count('R.size()!=840')==1
    source=source.replace('if(n<=1000)continue;', '').replace('R.size()!=840','R.size()!='+str(len(indices)))
    with tempfile.TemporaryDirectory() as path:
        dest=Path(path)
        (dest/'residual40.csv').write_text('index\n'+''.join(f'{n}\n' for n in sorted(indices)))
        (dest/'old.cpp').write_text(source)
        subprocess.run(['g++','-O3','-std=c++17','old.cpp','-o','old'],cwd=dest,check=True)
        subprocess.run(['./old'],cwd=dest,check=True)

def quartets(bases):
    import rational_halves, audit_rational_halves, composite_halves, audit_composite_halves
    for m in sorted(bases):
        if len(support(m))==1:
            a,b=rational_halves.check(m),audit_rational_halves.audit(m,False)
        else:
            a,b=composite_halves.check(m),audit_composite_halves.audit(m)
        assert a==b,(m,a,b)
        bits=a.split()
        assert len(bits)==(11 if m in (13,23) else 9)
        for j,item in enumerate(bits):
            if (m,j) in {(11,8),(21,8)}:
                assert item==('-' if m==11 else 'R')
            else:
                assert item.isdecimal() and int(item)>0
        print(m,a,flush=True)


def cubic183():
    """Independent check of the conductor-61 cubic and its six tests."""
    period=[i for i in range(1,61) if pow(i,20,61)==1]
    cube=Counter((i+j+k)%61 for i in period for j in period for k in period)
    square=Counter((i+j)%61 for i in period for j in period)
    assert len(period)==20
    assert len({cube[i]+square[i]-20*(i in period)-9*(i==0) for i in range(61)})==1
    f=lambda x:x**3+x*x-20*x-9
    assert all(f(x)%2 for x in range(2))
    assert [p for p in (2,3,5,7,11,13) if pow(p,20,61)==1]==[3,11]
    def norm(a,b,c):
        # Multiplication in Q[x]/(f) in basis 1,x,x^2.
        d,e,g=9*c,a+20*c,b-c
        h,i,j=9*g,d+20*g,e-g
        return a*(e*j-i*g)-d*(b*j-i*c)+h*(b*g-e*c)
    forms=[(-1,0,0),(1,4,-1),(-2,-4,1),(0,F(5,3),F(1,3)),
           (1,F(5,3),F(1,3)),(-1,F(-10,3),F(-2,3))]
    assert [norm(*q) for q in forms]==[-1,1,1,3,3,3] and norm(1,1,0)==-11
    rows=[]
    for t in (-4786,-445,4230):
        x=F(t,1000)
        assert f(x)*f(x+F(1,1000))<0
        mask=0
        for k,(a,b,c) in enumerate(forms):
            v=a+b*x+c*x*x
            assert abs(v)>(abs(b)+10*abs(c))/1000
            mask|=(v<0)<<k
        rows.append(mask)
    roots=[i for i in range(367) if f(i)%367==0]
    assert len(roots)==3
    for x in roots:
        mask=0
        for k,(a,b,c) in enumerate(forms):
            y=a+b*x+c*x*x
            v=pow(y.numerator*pow(y.denominator,-1,367),183,367)
            assert v in (1,366)
            mask|=(v==366)<<k
        rows.append(mask)
    span={0}
    for row in rows:span|={x^row for x in span}
    assert len(span)==64
    print('183, sign and character bit masks',rows)

def orbits():
    for name in ('twelve.py','audit_twelve.py'):
        subprocess.run([sys.executable,str(SIEVE/name),'145','183','205','435'],check=True)
    subprocess.run([sys.executable,str(HERE/'twist-exclusion-supports.py'),'615'],cwd=HERE,check=True)

def main():
    cubic183()
    sf={n for n in range(31,1001) if prod(support(n))==n}
    repeats={n for n in range(31,1001) if n not in sf and
             all(n//p<=30 for p in support(n) if n%(p*p)==0)}
    assert len(repeats)==28
    assert all(prod(support(n))==n and not profile(n) for n in EXTRA)
    hit={n for n in sf if profile(n)}
    assert (len(sf),len(hit))==(589,447)
    other=sf-hit | repeats | set(EXTRA)
    print(len(sf),'squarefree in [31,1000],',len(hit),'profile successes,',len(sf-hit),'remaining')
    small=(25,27,28,32,36,40,45,48,49,50,54,60,75,90,98,150)
    classes=Counter()
    direct=set()
    seen=set()
    for n in sorted(other):
        m=prod(support(n)-{2})
        if m in (1,3,5,7,15):
            assert any(n%b==0 and support(n)==support(b) for b in small),n
            classes['small']+=1
            continue
        b=m*gcd(n,2)
        assert n%b==0 and support(n)==support(b)
        if b==13:assert n//b>1
        if m in ORBIT:
            seen.add(m)
            classes['two-orbit']+=1
        else:
            direct.add(m)
            classes['quartet']+=1
    assert seen==ORBIT and len(direct)==75
    assert classes=={"small":16,"two-orbit":10,"quartet":152}
    print(len(other),'index obligations by method',classes)
    print(len(direct),'direct quartet conductors',sorted(direct),flush=True)
    if '--low' in sys.argv: low(hit)
    if '--quartets' in sys.argv: quartets(direct)
    if '--orbits' in sys.argv: orbits()

if __name__=='__main__':
    if not __debug__: raise SystemExit('Leave assertions enabled')
    main()
