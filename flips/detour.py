"""Check the small cochain table, macro path and a few scaled obstructions."""
from verify import *
from collections import Counter

# A facet i is (O,H_i,H_{i+1}); 6 denotes O.
# Per oriented side, give the value at its start and its end.
Uweights = {
    2:{1:(1,0, 1,1, 0,-1),2:(1,0, 1,1,-1,-1)},
    3:{1:(1,-1,1,1, 0,-1),2:(1,0, 1,1,-1,-1)},
    4:{1:(1,-1,1,1, 0,-1),2:(1,0, 1,1,-1,-1)}
}
Vweights = {
    1:{2:(-1,0,-1,-1,1,0),3:(0,-1,1,1,-1,-1),4:(1,1,-1,0,-1,-1)},
    2:{2:(-1,0,-1,1,0,0),3:(0,0,-1,-1,1,0),4:(0,-1,1,1,-1,-1)}
}

def field(weights):
    values = {}
    for i,row in weights.items():
        for j,entries in row.items():
            assert len(entries)==6 and max(map(abs,entries))<=1
            for k,(a,b) in enumerate(sides((6,j,j+1))):
                v,w=entries[2*k:2*k+2]
                assert abs(v+entries[2*k-1])<=1
                for u,z,l,r in [(a,b,v,w),(b,a,-w,-v)]:
                    assert values.setdefault((i,u,z),(l,r))==(l,r)
    return values


def check():
    fields = {'U':field(Uweights),'V':field(Vweights)}
    for i in [2,3,4]:
        for j in [1,2]:
            assert sum(Uweights[i][j])+sum(Vweights[j][i])==0
    print('All tangential bounds, shared edge restrictions and opposite curls verified.')
    path = [('V2',4,3), ('V1',3,2), ('U2',6,2), ('V1',2,6), ('U3',6,3),
            ('U4',6,3), ('V2',3,6), ('V2',6,5), ('V1',6,5), ('U2',2,3)]
    a,b = make9()
    costs = []
    for tag,j,k in path:
        c,i = tag
        w = fields[c][int(i),j,k]
        costs.append(sum(w))
        x = (U if c=='V' else V)+[O]
        [t] = [t for t in a if len(t)==3 and short_label(loc(t)[0])==tag]
        assert loc(t)[1]==(H+((0,0),))[j]
        a = move(a,t,sub(x[k],x[j]))
    assert a==b
    assert sum(costs)==16
    print('Ten-step path checked. Doubled costs',costs,'sum',sum(costs))
    for m in range(1,6):
        a,b = (scale(p,m) for p in make9())
        target = labels(b)
        assert sum(graph(sub(p,target[k])) for k,p in labels(a).items())==6*m**3
        changes = []
        for t,d,cut,put in legal(a):
            k,p = loc(t)
            u = next(z for z in put if len(z)==3)
            assert loc(u)[0]==k
            changes.append(l2(sub(loc(u)[1],target[k]))-l2(sub(p,target[k])))
        assert sorted(changes)==[1,m+1,m+1]
        print('Scale',m,'squared-distance changes',sorted(changes))
    return path


if __name__=='__main__':check()
