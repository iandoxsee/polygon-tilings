# An explicit progression with 99.5824% of primes available together

[Proof of the local criterion](local-words.md) · [Certificate generator and verifier](check_prime_pool.py) · [Full integers and log](prime-pool-checks.txt)

**Computer-assisted paper proof.** Let $Q=Q_0+jD$ for $j\ge0$ and $P=4(Q+1)$, with $Q_0,D$ in the [log](prime-pool-checks.txt). There is a single explicit set $\mathcal A$ of rational primes, containing $2,5,7,11,13,1033$, of relative prime density
$$
        \frac{242}{243}\left(1-\frac{2^{242}-1}{2^{256}}\right)
                    =0.9958239896797839\ldots .
$$
For **every** such sequence and **every** $n>30$ composed of primes in $\mathcal A$, some prime outside the discriminant first divides at $n$ to odd multiplicity. The index, exponents and number of prime factors are unrestricted. The sequences have real roots, $Q$ odd, $\gcd(P,Q)=1$ and unequal root magnitudes. The proof uses only the local criterion and finite computations, with the prime number theorem in fixed progressions for the density. No height estimate, GRH or earlier Lucas arithmetic draft is needed.

The density refers to individually allowed primes. Since all primes congruent to 1 modulo 729 are excluded, the generated integers have natural density zero. The progression itself has a very large modulus. The point of this example is a certificate that can be checked directly.

## Construction

Take $M=729=3^6$. The group $G$ of units modulo signs is cyclic of odd order 243. The checker takes the first 256 primes $l=8Mj+1$ in increasing order passing the following deterministic search. Try $a=2,\ldots,99$ in order and use the first
$$
             g=a^{(l-1)/M}\bmod l,\qquad
             \lambda=2+g+g^{-1}
$$
with $g^{M/3}\ne1$ and $\lambda(\lambda-64)$ a nonzero square. The last prime used is 7,581,601. Primality is checked by trial division. At each such prime take the smaller nonnegative root of $16(Q+1)^2=\lambda Q\bmod l$. This guarantees (2) of [Local words](local-words.md). Impose also
$$
                         Q\equiv4133\pmod{2\cdot4133^2}.
$$
The checker combines these conditions by CRT, with $Q_0$ the least nonnegative representative and $D$ the product of the moduli. It checks every congruence again on the result.

## Membership and proof

For each test and each of the 243 labels $a$ represented by $1\le a\le364$, $3\nmid a$, take the nonsquare bit of $1-g^a$. Subtract the first column from every column and drop that zero column. The resulting $256\times242$ binary matrix has rank 242 by elimination on both the rows and the columns. Denote its column space by $W$.

A prime $p$ belongs to $\mathcal A$ exactly when

1. $p\ne3$, $p\not\equiv\pm1\bmod729$, and $p$ is not a test prime.
2. Its vector of 256 Legendre bits is **zero or outside $W$**.

By CRT each bit vector has equal prime density independently of the allowed classes modulo 729. This proves the density formula. The [checker](check_prime_pool.py) implements membership by reduction in the column basis. In particular 2 has zero vector because the primes used are 1 modulo 8.

For any allowed $n>30$ the even vector $v_n$ from Local words is nonzero by evaluation at a primitive 243rd root in characteristic two. The columns above are the images of the basis $[a]+[1]$ of the even subspace, so the character vector of $C_n$ is nonzero and lies in $W$. It cannot agree with the vector of any index prime. Since $-1$ is a square at every test prime, this excludes both alternatives of (1) in Local words and proves the result.

Finally 4133 is a prime equal to $4\cdot1033+1$ and occurs to exponent one in $Q$. For every sequence here the quarter test at 1033 vanishes identically. The direct recurrence at that index gives 135 nonzero character bits, whereas the vector of 1033 has weight 136. This checks the distinction independently at one index. Run `python3 check_prime_pool.py` with assertions enabled to reconstruct the full example.
