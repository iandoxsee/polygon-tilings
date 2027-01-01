# Four cubic fields resolve the comparison at 651

[Calculation](bridge651.py) · [Output](bridge651.txt) · [Combined result](twist-exclusion.md#6-coverage-and-reproducibility)

**Computer-assisted proof draft.** The aim is an odd-multiplicity witness at $651$ and $1302$ for every admissible coefficient pair. The original four-branch test misses four ranks. We can change the symmetry and prove the missing square-class comparison using four cubic fields. This step works without computing a class group in degree 18 or 36. The remainder uses the earlier [two-orbit argument](../sieve/twelve.md) and shares its review requirements.

## 1. Getting a class in degree 18

Take $N=651=3\cdot7\cdot31$, $K=\mathbb Q(\zeta_N)^+$ of degree 180, $H=\langle64\rangle$ of order five, $k=K^H$ of degree 36 and $F=k^{\langle526\rangle}$ of degree 18. Both multipliers are one modulo 21. At 31 the second is minus one. Thus
$$
 F=W(\sqrt{21}),\qquad
 \operatorname{Gal}(W/\mathbb Q)=C_3\times C_3,
$$
where $W$ is the compositum of the cyclic cubics of conductors 7 and 31. Indeed the three indicated subfields are fixed by both multipliers, are real, and their compositum has degree 18.

Assume failure at $N$ or $2N$. Use $s=1,-1$ respectively, $\eta_i=\zeta_N^i+\zeta_N^{-i}$ and the adjusted factors of [§1](../sieve/twelve.md#1-the-data)
$$
 V_i=(P^2-2Q-sQ\eta_i)/(1+c\eta_i).
$$
No index prime can return since $21$ divides neither $30$ nor $32$. The two nontrivial twists are units since both $N$ and $N/3$ have multiple prime factors. Thus all valuations of $V_i$ are even. The moving digit and joint ranks both reach $180-36=144$. The prefix counts are $0,180$ for $c=0$, $120$ for $c=1$, $60$ for $c=-1$, and none for $Q\equiv2\bmod4$. By the [relative index argument](../sieve/orbit_index.md), $V_1$ has constant sign, all conjugates have the same constant dyadic digit and $V_i$ have equal square class within each $H$-orbit.

Write $v=N_{K/k}V_1$ and $w=N_{k/F}v$. In $K$ the class of $v$ equals that of $V_1$ by odd order, so $w$ represents $V_1/V_{526}$. All valuations of $w$ are even. It is totally positive, and the sum of two equal bits gives zero dyadic digit. The digit descends along the unramified dyadic extensions. Thus $F(\sqrt w)/F$ is everywhere unramified, including splitting at infinity, by the square-modulo-four argument in [§2](../sieve/twelve.md#2-passing-between-the-two-orbits).

Set
$$
 \mathcal A=\{5209,26041,31249,36457,52081,62497\}.
$$
Each prime splits completely in $K$. At each one the script enumerates $\mathbb P^1(\mathbb F_\ell)$ for $z=s(P^2/Q-2)$, requiring equal characters for $(z-\eta_i)/(1+c\eta_i)$ within orbits wherever defined, with numerator one at infinity. Only $2,-2,\infty$ survive for $c=0$, and only $-c$ otherwise. None is a branch, and the characters agree across all orbits. Since the homogeneous coordinates of $z$ are coprime, $V_1/V_{526}$ is locally square at every place above $\ell$. Complete splitting implies the same for $w$ in $F$.

## 2. Removing the quadratic step

**Lemma.** Every everywhere-unramified quadratic character of $F$ trivial at all places over $\mathcal A$ is trivial.

If the space of such square classes is nonzero, it contains a nonzero class fixed by the involution over $W$. Take the sum with the conjugate if the original class is not fixed. Its extension $J/F$ is Galois over $W$ of total degree four. At 3, $W$ is unramified and $F/W$ ramifies. Inertia in $J/W$ therefore has order two and maps onto the quotient of order two. This excludes the cyclic group of order four, whose only subgroup of order two is the kernel. Consequently $J=F(\sqrt a)$ for some $a\in W^\times$.

The field $W(\sqrt a)$ is totally real, splits over all primes in $\mathcal A$ and is unramified over $W$ outside 3 and 7, since $F/W$ is obtained by adjoining $\sqrt{21}$. Thus $a$ is totally positive with even valuations outside 3 and 7.

Take the four norms of $a$ to the cubic subfields $L$ of $W$. Each retains positivity, even valuations away from 3 and 7 and local squareness above $\mathcal A$. Section 3 proves that each of these norms represents a rational class. In $W$ their product is
$$
 \prod_L N_{W/L}a=a^3 N_{W/\mathbb Q}a,
$$
since the identity occurs four times and every other group element once. Thus $a$ itself represents a rational class. All ramification indices in $W/\mathbb Q$ are odd. The possibilities are therefore $1,3,7,21$. The first and last are square in $F$. The other two give ramification at two even after unramified base change to $F$, a contradiction. This proves the lemma once the cubic calculation is supplied.

The norm argument extends to elementary abelian groups of odd prime exponent. For $C_p^d$, $d\ge2$, the number of index-$p$ subgroups containing the identity exceeds the number containing any fixed nonidentity element by $p^{d-1}$, which is odd. This reduces the moving square classes to degree $p$ provided the local conditions descend under those norms.

## 3. Cubic certificate

Index the fields by the indicated linear combinations of the cubic character logs modulo 7 and 31, normalized using 3. Let $f$ denote the conductor. The arithmetic uses the three sums of primitive $f$th roots over the three character cosets. Their sum is $\mu(f)=\pm1$. For $f=217$, the nonzero multiples of either conductor prime have constant coefficients within each such set in every product, and the roots on each set sum to $-1$. This gives multiplication by convolution. The trace determinant is checked to be $f^2$, the field discriminant by the conductor-discriminant formula for the two nontrivial characters. Hence the three periods are an integral basis.

Let $T$ consist of every place over a rational prime at most 48. The Minkowski bound $2f/9<49$ shows that inverting $T$ kills the class group. A class with even valuations outside $3,7$ has a $T$-unit representative, by dividing out a generator squared for its half-ideal outside $T$. The $T$-unit square-class space has dimension $3+|T|$ by Dirichlet, counting the sign. Its fixed subspace consists precisely of rational $T$-unit classes by the odd degree norm, and has dimension one plus the number of rational primes at most 48. If $\sigma$ generates the cubic group, the image of $1-\sigma$ therefore has dimension $2+2s$, where $s$ counts the completely split primes at most 48.

Test valuation parity at every place over these split primes except 3 and 7, together with the Legendre symbols at **every** place over $\mathcal A$. These tests annihilate the candidate and its conjugates. The script exhibits the following ranks on the image of $1-\sigma$.

| Character | $f$ | Small split primes | Dimension | Rank |
|---|---:|---|---:|---:|
| $(1,0)$ | 7 | 13, 29, 41, 43 | 10 | 10 |
| $(0,1)$ | 31 | 2, 23, 29, 47 | 10 | 10 |
| $(1,1)$ | 217 | 11, 19, 29, 37 | 10 | 10 |
| $(1,2)$ | 217 | 3, 5, 17, 29 | 10 | 10 |

For witnesses the program uses small integral period combinations with absolute norm supported on the chosen small primes. It evaluates the product with a cyclic conjugate and includes all translates. At a small split prime it finds a unital map of the multiplication table to the prime field, then rotates it for the other two maps. If a tested prime divides the norm, only witnesses with just one zero residue there are used, so the norm exponent supplies its valuation. At auxiliary primes the maps come directly from primitive roots of unity. Full rank proves injectivity on the moving subspace without needing generators for the entire unit group. The candidate is therefore fixed and rational, as required.

## 4. Finishing the descent

The lemma makes $w$ square, proving the comparison of the two orbits. For the ten traces starting at 1 and 526 all collisions require 31, where inertia contains $H$. Indeed at either other index prime the complementary conductor still contains an unaffected odd prime, forcing the positive sign in the trace congruence, and the ten indices are distinct modulo 31. Now apply the final descent of [twelve.md](../sieve/twelve.md). For all four twists the two implementations give global, torsion and tangent ranks $1296,48,672$ and the second verifies the five additional independent center columns. The deep directions fail the matrix test and every applicable shallow quadratic has no solution. This excludes failure at both bases and [sampling](../sieve/index-reduction.md) covers every positive exponent on this support, with arbitrary powers of two.

## 5. Independent numerical check

[Second calculation](bridge651-audit.py) · [Output](bridge651-audit.txt)

The second implementation dispenses with the small-prime valuation tests. It constructs the subgroups directly from cubes and lifts the norms from a single completely split prime $314929931$. Each of the three conjugates of the chosen test elements has absolute value at most $3\cdot3\cdot60=540$, since each period has at most 60 terms and all coefficients have absolute value at most three. Twice $540^3$ is less than the modulus, so the least absolute residue recovers the exact norm up to sign. The calculation determines the entire binary span of the moving images using **only** the six auxiliary primes. All four spans have size $1024=2^{10}$. This proof of rank needs no multiplication table or integral basis. The [bitset test](../sieve/audit_bridges.py) separately verifies the split conditions over all six primes and the auxiliary primes for 615 and 663.

Run both commands with assertions enabled beside the sibling sieve directory.

~~~sh
python3 bridge651.py
python3 bridge651-audit.py
~~~

Both implementations share the mathematical reductions. The global proof has not been formalized.
