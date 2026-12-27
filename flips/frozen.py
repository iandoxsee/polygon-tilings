"""Two isolated endpoints on a mildly concave dodecagon."""
from tiles import *


def star():
    a,b = set(),set()
    for i in range(6):
        j=(i+1)%6
        a.add(canonical(O,U[i],U[j]))
        a.add(quad(U[i],U[j],V[j]))
        a.add(canonical(U[i],add(U[i],V[i]),add(U[i],V[j])))
        b.add(canonical(O,V[i],V[j]))
        b.add(quad(V[i],V[j],U[i]))
        b.add(canonical(V[j],add(U[i],V[j]),add(U[j],V[j])))
    return frozenset(a),frozenset(b)


def check():
    a,b = star()
    expected = tuple(p for i in range(6) for p in [add(U[i],V[i]),add(U[i],V[(i+1)%6])])
    assert boundary(a)==boundary(b)==set(sides(expected))
    print('Boundary coordinates',expected)
    print('Boundary directions in multiples of 30°',directions(expected))
    # The vertices have alternately angles 15+60i and 45+60i from the origin
    # so the cycle is simple and positively oriented.
    assert a.isdisjoint(b)
    for m in [1,2,3,5,10]:
        u,v = scale(a,m),scale(b,m)
        assert u.isdisjoint(v)
        assert cycle(u,False)==cycle(v,False)
        for state in (u,v):
            assert not list(legal(state))
            assert len(labels(state))==12*m*m
        lu,lv=labels(u),labels(v)
        assert lu.keys()==lv.keys()
        assert {l2(sub(p,lv[k])) for k,p in lu.items()}=={m*m}
        print('Scale',m,'tiles',len(u),'legal moves',len(list(legal(u))),len(list(legal(v))))



def translate(t,x):return canonical(*(add(v,x) for v in t))


def twist(state):
    # V -> V rotated clockwise by 60 degrees.
    def turn(p):
        a,b,c,d = p
        return a,b,c+d,-c
    return frozenset(canonical(*(turn(p) for p in t)) for t in state)


def room(word):
    a,b = star()
    shift = add(add(U[0],V[0]),add(U[0],V[1]))
    return frozenset(translate(t,mul(shift,i)) for i,w in enumerate(word)
                     for t in [a,b][int(w)])


def chain_check():
    assert set(map(twist,star()))==set(make12()[:2])
    for r in range(1,6):
        cases = {room(bin(i)[2:].zfill(r)) for i in range(2**r)}
        assert len(cases)==2**r
        perimeters = set()
        for patch in cases:
            assert not list(legal(patch)) and len(patch)==18*r
            perimeters.add(cycle(patch,False))
            pure = twist(patch)
            assert Counter(map(kind,pure))==Counter(U=6*r,V=6*r,S=6*r)
        assert len(perimeters)==1 and len(perimeters.pop())==10*r+2
        print('Rooms',r,'isolated examples',len(cases))


if __name__=='__main__':
    check();chain_check()
