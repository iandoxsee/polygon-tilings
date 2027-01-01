# Testing one field component of the index vector

[Local words](local-words.md) · [Supply of tests](local-supply.md) · [Finite checker](check_targeted.py)

**Paper argument for review.** Two conclusions use different parts of the method.

* For density one of eligible coefficient pairs, **252 local tests suffice** to give a common set of primes of relative density greater than $1-2^{-124}$ containing **every prime below $2^{127}-1$**. All indices above 30 supported on that set have witnesses. This is an existence theorem. The actual auxiliary primes could be extremely large.
* For the individual pair **$(56,15)$**, all indices above 30 supported on the explicit set of §4 have witnesses. Its relative prime density is $2/3-1/131072$. This example is in the odd-index class left open by the [general argument for 15](q15.md). It uses only small finite tests and the elementary cyclotomic reduction.

Here and below the exponent of every allowed prime is unrestricted. Each particular set of allowed primes generates integers of natural density zero. We use the definitions, coefficient populations and witness convention of Local words.

## 1. Realizing selected linear functionals

Let $M$ be odd and $G=(\mathbb Z/M)^\times/\{\pm1\}$ cyclic of odd order $N>1$. Write $g$ for a generator of $G$ and
$$
 c(a)=[4\min(a\bmod M,-a\bmod M)>M].
$$
Suppose $c$ has some nonzero Fourier coefficient at a primitive $N$th root over the binary field. Set $e=\operatorname{ord}_N(2)$. There exists a primitive $N$th root $z$ in $E=\mathbb F_{2^e}$ such that **any** binary linear functional on
$$
                        V(v)=\sum_{j=0}^{N-1} v(g^j)z^j
$$
can be realized by one local test, in the sense of [Supply §§2–4](local-supply.md). In particular any finite list of these tests can be realized simultaneously for density one of eligible pairs, also on the fixed lines and the special prime family there.

To verify the claim, take the field $K$ of Supply §2 with the prescribed primes under square roots, and the allowed enlargements for the required coefficient population. Consider the linear map from binary vectors to $K^\times/K^{\times2}$ given by
$$
                          v\mapsto B_v=\prod_{a:v(a)=1}(1-\zeta_M^a).
$$
Its kernel is contained in $\ker V$. Indeed a square would imply that the bit correlation $\sum_a v(a)c(ua/2)$ is constant as $u$ varies. This uses only the automorphism sending $\zeta_M$ to $\zeta_M^2$, real signs and the fact that $M$ is odd, exactly as in Supply §2. Taking the nonzero primitive frequency of $c$ forces $V(v)=0$, choosing $z$ to be the inverse frequency in the correlation convention. This argument needs only **one** such frequency.

Consequently each functional on $V$ factors through the image of the square classes. By elementary multiquadratic Galois theory any functional on that image is realized by an element of the Galois group over $K$ after adjoining the square roots of the factors. Indeed a basis of independent square classes allows arbitrary independent signs on its square roots. The conjugates are all included, as changing $a$ to $-a$ multiplies the factor by a square in $K$. Chebotarev and the finite batches of Supply §§3–5 now apply to this *specified* word. As there, the place over each auxiliary prime fixes the choice of ratio. Repetitions are allowed at distinct auxiliary primes.

For $n>30$ supported on primes prime to $M$ and nonidentity in $G$, the vector
$$
                  v_n=[n/\operatorname{rad}(n)]\prod_{p\mid n}(1+[p])
$$
has $V(v_n)\ne0$ by faithfulness. Thus $e$ tests suffice before handling the twist, by taking a coordinate basis. Restricted to functionals of this one projection this count is optimal when $N=2^e-1$. In fact prime powers $p^a$ for one prime $p$ mapping to $g$ attain every nonzero field value as $a$ varies over sufficiently large positive integers. The optimality concerns separation on the full collection of admissible indices before additional exclusions.

## 2. A small exact check for a large order

Take $M=2^{127}-1$ and $N=2^{126}-1$. The checker verifies primality of $M$ by Lucas–Lehmer and the complete factorization
$$
             N=3^3\cdot7^2\cdot19\cdot43\cdot73\cdot127\cdot337
               \cdot5419\cdot92737\cdot649657\cdot77158673929.
$$
It checks that $g=21$ generates $G$. For $\sigma c(a)=c(ga)$ the operator
$$
                       \prod_{r\mid N,\ r\ \mathrm{prime}}
                               (1+\sigma^{N/r})
$$
annihilates every imprimitive frequency. On $c$ at $a=2$ exactly 1043 of its 2048 summands are one. Thus a primitive frequency exists, since $N$ is odd and the Fourier transform is invertible. We have $e=126$.

Use 126 coordinate tests from §1 and another 126 copies of the first, all at different primes. Prescribe all primes below $M$ as squares in every test, and any further finite list of primes outside $0,\pm1\bmod M$ as desired. This is a finite prescription. The auxiliary primes are $1\bmod 4M$ and can avoid all prescribed primes. Remove $M$, all primes $\pm1\bmod M$, and the auxiliary primes. Also remove those primes whose auxiliary Legendre vector is in the nonzero image of the coordinate-and-copy map. This image has $2^{126}-1$ nonzero vectors, since the first 126 coordinates are independent. By CRT and the prime number theorem for fixed progressions the resulting prime density is
$$
                    (1-1/N)(1-(2^{126}-1)/2^{252})>1-2^{-124}.
$$
No prescribed prime is removed. The word vector of the homogeneous cyclotomic factor $C_n$ is nonzero in that image. It therefore excludes both signs of a square and both signs of an index prime times a square, giving a witness by [Local words §1](local-words.md). The numerical check certifies the Fourier condition only. It does not construct a sequence or a batch of 252 auxiliary primes.

## 3. Using the symmetry of the actual index vectors

Even the $e$ coordinates can sometimes be reduced. Suppose $e=2d$, $2^d=-1\bmod N$, and $N<2^d+1$. Then **$d$ coordinate combinations** suffice in §1 before handling the twist.

Indeed write $V(v_n)=z^j\prod_i(1+z^{a_i})$. Its conjugate under $x\mapsto x^{2^d}$ is $z^{-2j-\sum_i a_i}V(v_n)$. As 2 is invertible modulo $N$, this places it on one of the $N$ lines $z^b\mathbb F_{2^d}$ in $E$. Choose any of the $2^d+1$ lines over this subfield outside that list and take the $d$ binary coordinates of the quotient by this line. They cannot all vanish on $V(v_n)$. The original proof of separation for arbitrary vectors would fail with this kernel.

For instance $M=3^b$ with $b\ge4$ gives $N=3^{b-1}$ and $d=3^{b-2}$ by the order of 2 modulo powers of 3 (or lifting $4-1$). The order-$3$ invariance obstruction of [Supply §1](local-supply.md) gives a primitive coefficient at every such $b$. Here $3d<2^d+1$, so this works throughout the family. Additional copies handle the twist as in §2.

## 4. An elementary certificate at a fixed pair

Set $P=56$, $Q=15$. We use $U_j$ from Local words. The discriminant is $4\cdot769$, the roots are positive and distinct, and $C_n>0$ for $n>30$. For each test prime $l$ in the table, write $f_l(d)$ for the nonsquare bit of $U_d$ modulo $l$. All arguments $d$ will be odd and coprime to 3.

| First zero $h$ modulo $l$ | Prime $l$ | Values of $f_l$ on the three folded classes $1,2,4\bmod9$ |
|---|---|---|
| 9 | 953 | 001 |
| 9 | 31439897 | 001 |
| 18 | 19 | 011 |
| 18 | 3331 | 010 |
| 18 | 473419 | 001 |

The table works even for the inert primes at rank 9. A direct check is enough. The companion matrix raised to $h$ is $U_{h+1}I$ modulo $l$, with a nonzero scalar. Hence $f_l$ has period dividing $4h$ on the units, and we check every unit modulo $4h$. The same calculation shows that $f_l$ is a homomorphism on these units for each of the following seven pairs $(h,l)$:
$$
 (3,3121),\ (4,1553),\ (6,11),\ (6,281),\ (8,17),\ (12,9646561),\ (24,3150529).
$$
All prime factors of these ranks are 2 or 3.

Define the set $\mathcal A$ by taking odd primes $p\equiv\pm2,\pm4\bmod9$, excluding the twelve test primes and $3,5,7,769$. Write $B$ for the seven primes in the last display together with $3,5,7,769$. Further exclude $p$ only when **all three** conditions hold:

1. $p\equiv1\bmod8$.
2. $p$ is a square modulo every prime of $B$.
3. Its vector of nonsquare bits at the five table primes in order is in $\{11101,11011,00110\}$.

The initial density is $2/3$. Within the four allowed classes modulo 9, the bit modulo 3 is balanced. CRT gives all the other independent bits and the four odd classes modulo 8, so the final density is
$$
             \frac23\left(1-\frac14\frac1{2^{11}}\frac3{2^5}\right)
                  =\frac23-\frac1{131072}.
$$

For any $n>30$ supported on $\mathcal A$, expand $C_n=\prod_{d\mid n}U_d^{\mu(n/d)}$. Its first five sign bits are the table applied to $v_n$ on the folded group of order 3. All factors of $n$ are nonidentity there, so $v_n$ is nonzero and even. The three possible differences of two columns give exactly the three vectors in condition 3. In particular $C_n$ is nonsquare.

If $n$ is a prime power $p^a$, an old prime in $C_n$ would be $p$ and have ratio order 1 by Local words §1. This contradicts the exclusion of the discriminant primes. For two or more distinct prime factors, the seven homomorphisms contribute zero since two or more multiplicative differences kill a homomorphism. The four remaining primes of $B$ also give square residues:

* Modulo 3 and 5, $U_d=P^{d-1}$, so $C_n=P^{\varphi(n)}$.
* Modulo 7, $U_d=(-Q)^{(d-1)/2}$ for odd $d$, so $C_n=(-Q)^{\varphi(n)/2}$.
* Modulo 769, $U_d=d(P/2)^{d-1}$ by the repeated root. The extra product $\prod_{d\mid n}d^{\mu(n/d)}$ is 1 since $n$ has at least two distinct prime factors.

Here $4\mid\varphi(n)$. Finally $U_d\equiv1\bmod8$ for every odd $d$ by the recurrence, so $C_n\equiv1\bmod8$. If $C_n=q y^2$ for an index prime $q$, then $q$ satisfies all three exclusion conditions, a contradiction. This proves the fixed-pair assertion without any return theorem or height estimate.

Run `python3 check_targeted.py` with assertions enabled. It also compares the word patterns to the actual homogeneous factors at 91 indices through 749 before the simultaneous three-condition exclusion.
