for p,ls in [(277,[1109,1663,4987]),(349,[3491,8377])]:
    r=(p-1)//12
    fold=lambda x:min(x%p,-x%p)
    a=next(k for k in range(2,p) if len({fold(pow(k,i,p)) for i in range(p)})==6*r)
    g=pow(a,6,p)
    orbits=[[fold(pow(a,j,p)*pow(g,i,p)) for i in range(r)] for j in range(6)]
    print(p,a,g)
    for l in ls:
        w=next(x for x in range(2,l) if pow(x,p,l)==1)
        h={pow(x,2,l) for x in range(1,l)}
        eta=lambda i:(pow(w,i,l)+pow(w,-i,l))%l
        for c in [0,1,-1,3]:
            t=lambda x:(x if c==3 else 1+c*x)%l
            groups=[[(eta(i),t(eta(i)) in h) for i in o] for o in orbits]
            hits=[]
            for z in range(l+1):
                patterns=[]
                for o in groups:
                    v=None
                    for x,bit in o:
                        b=(z-x)%l if z<l else 1
                        if not b:continue
                        k=(b in h)^bit
                        if v==None:v=k
                        elif v!=k:break
                    else:
                        patterns.append(v)
                        continue
                    break
                else:
                    assert len(set(patterns))==1
                    hits.append(z if z<=l//2 else z-l if z<l else 'inf')
            print(l,c,hits)
