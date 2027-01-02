"""The order-three part of the degree-nine comparison at 921."""

p=307
g=5
D=9

def rank(rows):
    piv={}
    for x in rows:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)

def product_mod3(a,b):
    # Z/3[C_p], using base 2^16 since 4*p < 2^16
    def encode(v):return sum(x<<(16*i) for i,x in enumerate(v))
    c=encode(a)*encode(b)
    return [(((c>>(16*i))&65535)+((c>>(16*(i+p)))&65535))%3 for i in range(p)]

def run():
    assert __debug__ and all(p%j for j in range(2,18))
    powers=[pow(g,i,p) for i in range(p-1)]
    assert len(set(powers))==p-1
    assert powers.index(3)%D==0 and powers.index(2)%D in (3,6)
    assert powers.index(2)%2
    # Signs of the 9 conjugates of N(real p / L) E_5.
    signs=[sum(a*g//p for a in powers[i:(p-1)//2:D])%2 for i in range(D)]
    assert rank(sum(signs[(i+j)%D]<<j for j in range(D)) for i in range(D))==9
    # Its residue and shifts in F_3[Z]/Phi_p.
    one=[1]+[0]*(p-1)
    u=one
    for a in powers[:(p-1)//2:D]:
        z=[0]*p
        for j in range(-2,3):z[j*a%p]=1
        u=product_mod3(u,z)
    def norm(a):return tuple((x-a[-1])%3 for x in a[:-1])
    assert norm(product_mod3(u,u))==norm(one)
    def shift(v,j):return [v[t*pow(g,j,p)%p] for t in range(p)]
    def order(v):
        B=[one]
        for i in range(D):B+=[product_mod3(a,shift(v,i)) for a in B]
        return len(set(map(norm,B)))
    assert order(u)==128
    assert order(product_mod3(u,shift(u,3)))==64
    print('921: real signatures 9/9, residues 7/9, moving residues 6/6')
if __name__=='__main__':run()
