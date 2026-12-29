"""Exhaustive return obstruction for H=125, q=751, all exponents a>=2."""
q=751
D=(1,72,73)
assert 72**2%q==(-73)%q and 72**3%q==1
assert q%4==3 and pow(2,50,125)==124
# Upper and lower halves of the original signed list give exactly these bits.
def row(x,k):
    return sum(1 for z in range(-k,k+1) if z%5 and z%q==x%q)%2
# Independent prefixes, incrementing with the new points k and -k.
def words():
    bits=[0]*q
    for k in range(5*q):
        if k%5:
            bits[k%q]^=1
            bits[-k%q]^=1
        if k in (0,1,75,750,751,752,2847,3754):
            for x in range(1,23):
                assert bits[x]==row(x,k)
        yield sum((sum(bits[u*y%q] for u in D)%2)<<(y-1) for y in range(1,23))
W=set(words())
full=(1<<22)-1
assert not any(v^full in W for v in W)
print("ordered pairs",(5*q)**2)
print("orbit rows",22,"distinct words",len(W))
print("complementary word pairs",0)
