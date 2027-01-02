"""Two terminal coordinates on skip-one quartets. Vertex data adapted from audit-sign-graph.py."""
from math import isqrt
from functools import cache


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def insert(piv,x,y):
    while x:
        k=x.bit_length()
        if k not in piv:
            piv[k]=x,y
            return
        a,b=piv[k]
        x^=a
        y^=b
    assert not y


def check(p):
    assert p%24==17 and all(p%i for i in range(2,isqrt(p)+1))
    d=p//2
    I=range(1,d+1)
    allbits=(1<<d)-1
    one=(1<<p)-2
    def fold(i):
        return min(i%p,-i%p)
    def eta(i):
        return (1<<(i%p))^(1<<(-i%p))
    def mul(x,y):
        v=0
        for j in indices(y):
            v^=(x<<j & (one+1))^(x>>(p-j))
        return v^(one+1 if v&1 else 0)
    @cache
    def s(i):
        return sum(1<<(i*j%p) for j in range(1,p,2))
    # Construct dual probes. With a defect, only differences of real
    # signs in the same seventh-power coset are used.
    defect=p in (113,953,2297)
    digits={}
    signatures={}
    joint={}
    def add(l,v):
        insert(digits,l,0)
        insert(joint,(v<<p)|l,0)
        while v:
            k=v.bit_length()
            if k not in signatures:
                signatures[k]=v,l
                return
            a,b=signatures[k]
            v^=a
            l^=b
    add(one,allbits)
    for a in range(1,p,2):
        add(s(a)^s(1),sum((i*a//p%2)<<(i-1) for i in I))
    assert len(joint)==d and len(digits)==len(signatures)==d-3*defect
    k=next(t for t in range(1,8) if not defect or pow(2,t*((p-1)//7),p)==1)
    if defect:
        # Check (1+Frob^k)B is contained in the circular digits.
        for i in I:
            insert(digits,eta(i)^eta(i<<k),0)
        assert len(digits)==d-3
    def probe(v):
        l=0
        while v:
            a,b=signatures[v.bit_length()]
            v^=a
            l^=b
        return l
    cosets=[]
    probes=[0]*d
    if defect:
        H={fold(pow(j,7,p)) for j in I}
        assert len(H)*7==d
        cosets=sorted({sum(1<<(j-1) for j in {fold(i*h) for h in H}) for i in I})
        assert len(cosets)==7
        for C in cosets:
            for i in indices(C):
                probes[i]=probe((1<<i)^(C&-C))
    else:
        probes=[probe(1<<i) for i in range(d)]
    # Transpose to evaluate many masked digits by XOR.
    dual=[0]*(d+1)
    for j,z in enumerate(probes):
        for i in indices(z&((1<<(d+1))-1)):
            dual[i]|=1<<j
    @cache
    def sign(x):
        v=0
        for i in indices(x&((1<<(d+1))-1)):
            v^=dual[i]
        return v
    orbits=[]
    masks=[]
    used=set()
    for j in I:
        if j in used:continue
        orbit=[]
        i=j
        while i not in used:
            orbit.append(i)
            used.add(i)
            i=fold(2*i)
        assert i==j
        orbits.append(orbit)
        masks.append(sum(eta(i) for i in orbit))
    f,r=len(orbits[0]),len(orbits)
    assert f>=9 and f*r==d and r>1 and r%2==0
    assert all(mul(t,t)==t for t in masks)
    from math import gcd
    print(p,'f,r',f,r,'defect',d-len(digits),'period',k,'orbit',f//gcd(4*k,f),flush=True)
    @cache
    def real(a,b,h):
        z=0
        for j in I:
            x,y=fold(j*a),fold(j*b)
            flip=False if not h else ((6*x<p*(1 if h==1 else 2))^(6*y<p*(1 if h==1 else 2)))
            if (x>y)^flip:z |= 1<<(j-1)
        return z
    @cache
    def den(i,h):
        if not h:return 0
        z=s(i)^s(3*i)
        if h==1:z ^= s(2*i)^s(6*i)
        return z
    @cache
    def table(i,h):
        # Each edge digit uses the orientation anchor - spectator.
        def arm(a):
            return s((a+i)%p)^s((a-i)%p)^den(a,h)^den(i,h)
        # s_{a+i}+s_{a-i}=eta_i/(eta_a+eta_i)
        A,B=arm(1),arm(2)
        assert mul(A^den(1,h)^den(i,h),eta(1)^eta(i))==eta(i)
        def words(X):
            return [sign(mul(w,X)) for w in masks[:-1]]
        return real(1,i,h),real(2,i,h),words(A),words(B)

    def test(c,e,h):
        assert len({1,2,c,e})==4
        assert fold(2*c)!=e and fold(2*e)!=c
        a,b,A,B=table(c,h)
        u,v,U,V=table(e,h)
        # Dummy single-edge signs are used only in pairs.
        J=(~((a^v)|(b^u)))&allbits
        piv={}
        if defect:
            S=real(1,2,h)^real(c,e,h)
            lr=(a^v)&S
            for C in cosets:
                if any(C&t==C for t in (J,lr,allbits^J^lr)):return False
                insert(piv,C&J,0)
        initial=len(piv)
        for i in range(r-1):
            insert(piv,J&(A[i]^V[i]),0)
            insert(piv,J&(B[i]^U[i]),0)
        return len(piv)-initial==2*r-2

    for h in (0,-1,1):
        total=failed=old=new=chosen=missing=0
        sets=[]
        for orbit in orbits:
            vs=[i for i in orbit if i>2]
            m=len(vs)
            assert m%2==0 and all(fold(2*a)==b for a,b in zip(vs,vs[1:]))
            stops=m-2 if len(vs)<f else m
            ok=[test(vs[i],vs[(i+2)%m],h) for i in range(stops)]
            total+=stops
            failed+=ok.count(False)
            # Disjoint blocks of 4 or 6. Only n/2 tests.
            tiled=[]
            i=0
            while i<m:
                last=m-i==6
                tiled.extend(i+j for j in ([0,2,3] if last else [0,1]))
                i+=6 if last else 4
            assert len(tiled)*2==m
            missing+=sum(not ok[i] for i in tiled)
            selected=[i for i in tiled if ok[i]]
            def count(edges,hub):
                groups=list(range(m+1))
                def join(a,b):
                    if groups[a]==groups[b]:return
                    x,y=groups[a],groups[b]
                    for j,z in enumerate(groups):
                        if z==y:groups[j]=x
                for i in edges:
                    join(i,(i+2)%m)
                    if hub:join((i+1)%m,m)
                return len(set(groups[:m]))-1
            if count(selected,True)>0:
                for i,z in enumerate(ok):
                    if z and i not in tiled:
                        selected.append(i)
                        if count(selected,True)==0:break
            old+=count(selected,False)
            new+=count(selected,True)
            chosen+=len(selected)
            sets.append((vs,selected))
        print('center',h,'failed/total',failed,total,'tile misses',missing,'chosen',chosen,
              'old/new excess',old,new,flush=True)
        for k in ([0,2] if h==0 else [3]):
            @cache
            def root(i):
                return eta(i) if not k else s(i)^s(k*i)
            def tr(z):
                return sum((((z&w).bit_count()//2)%2)<<i for i,w in enumerate(masks))
            @cache
            def label(i):
                return tr(mul(root(1)^root(2),root(i)))
            allbits2={}
            for vs,selected in sets:
                H=tr(mul(root(1),root(2))^mul(root(vs[0]),root(vs[2])))
                for i in selected:
                    a,b,c=[vs[(i+j)%len(vs)] for j in range(3)]
                    first=tr(mul(root(1)^root(2),root(a)^root(c)))
                    second=tr(mul(root(a)^root(2),root(1)^root(c)))
                    assert first==label(a)^label(c) and second==label(b)^H
                    insert(allbits2,first,0)
                    insert(allbits2,second,0)
            assert len(allbits2)>=r-1-new
            print('   residue case',k,'rank',len(allbits2))
        table.cache_clear()

if __name__=='__main__':
    assert __debug__
    for p in (41,113,137,521,953,1601,1889,2297):
        check(p)
