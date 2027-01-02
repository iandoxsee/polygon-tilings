# The ordinary class obstruction at 903

[Exact checks](arithmetic-903.py) · [Output](arithmetic-903.txt) · [Odd-action descent](inertia-reduction.md) · [Paired criterion](orbit-ambiguity.md)

**Paper proof with finite certificates.** Put
$$
 K=\mathbb Q(\zeta_{903})^+,\quad G=\operatorname{Gal}(K/\mathbb Q),
 \quad L=\mathbb Q(\zeta_7)^+\mathbb Q(\zeta_{43})^+ .
$$
Here $903=3\cdot7\cdot43$, $|G|=252$, $[L:\mathbb Q]=63$ and $T=\operatorname{Gal}(K/L)$ is the Sylow 2-subgroup. Let $J=G[3]=\langle209,130\rangle$, of order nine, with generators written as multipliers modulo sign. For an odd group $A$ use $e_A=1-|A|^{-1}\sum_{a\in A} a$ on 2-primary modules. Its image is called the moving part. Write $C_F$ for the 2-primary ordinary class group of a number field $F$.

**Claim.** $e_J C_K=0$. This holds simultaneously for every order-three subgroup of $G$, including $H=\langle209\rangle$. There is a genuine obstruction on the order-seven component, described below. This note supplies the class input for the paired test. The initial Lucas signs and the subsequent local Jacobian calculations require separate checks.

## 1. A uniform sufficient criterion

Let $K/\mathbb Q$ be any totally real abelian extension of odd conductor $N$, $T$ its Sylow 2-subgroup, $L=K^T$ and $J$ an odd subgroup. The following two hypotheses suffice for $e_J C_K=0$.

1. The ordinary class number of $L$ is odd and all real signatures of units of $L$ occur.
2. The quadratic residue bits of units at the primes of $L$ over $N$ span, after $e_J$ projection, the entire moving space of bits on that set of primes.

In the second hypothesis use **one simultaneous matrix** across the primes. Separate tests suffice if the components being tested have disjoint character support.

Suppose the conclusion fails. By class field theory and duality there is a nonzero moving space of square classes of $K$ giving extensions unramified at finite places and split at every real place. The dual action inverts characters and preserves the moving part. This is a $T$-stable binary space, so the [fixed-vector argument](inertia-reduction.md#2-two-ways-to-descend-a-potential-obstruction) gives a nonzero $T$-fixed class $[u]$ in it. Choose $a\in J$ with $a[u]\ne[u]$. If $b_\tau^2=\tau u/u$ for $\tau\in T$, the ratios $b_\tau/a(b_\tau)$ form a cocycle since signs cancel. Hilbert 90 gives a representative in $L$ for $[u/a(u)]$. Applying $e_J$ downstairs preserves its nonzero restriction upstairs. Thus we have a nonzero moving class $[y]$ of $L$, positive everywhere, unramified outside $N$ since $K/L$ is unramified there, including at two.

Hilbert reciprocity with any global unit makes the parities of its valuations over $N$ orthogonal to the corresponding residue bits of the unit. Here “its valuations” refers to $y$. Indeed an unramified quadratic character kills local units, the real terms vanish by positivity, and at the odd primes of $N$ the symbol is the usual residue character raised to the valuation. These parities lie in the moving space. Odd averaging is self-adjoint and idempotent for the permutation dot product, so the moving space is nondegenerate. Hypothesis 2 forces zero parities. Now $y$ is totally positive with even valuations everywhere. Odd class number makes it a unit modulo squares and full unit signatures make that unit a square, a contradiction. This argument needs neither cyclicity of $T$ nor a condition on the splitting of the primes of $N$ in $K/L$.

## 2. Verifying the odd field

Here $\operatorname{Gal}(L/\mathbb Q)=C_3\times C_{21}$. We check the primitive components of all its nontrivial cyclic quotients, counting quotients with the same kernel once. Use local exponents with respect to 3, a generator at both 7 and 43. The weights in the table give the sum of the indicated local exponents times their weights modulo the quotient degree $d$. The conductor is $f$. Characters of exact order $d$ in the quotient have primitive conductor $f$ because each displayed weight is nonzero modulo $d$.

| $f$ | $d$ | Weights | Sign ranks on exact order $d$ |
|---:|---:|---|---|
|7|3|1|2|
|43|3|1|2|
|301|3|$(1,1),(1,2)$|2, 2|
|43|7|1|6|
|43|21|1|12|
|301|21|$(7,1),(14,1),(7,3)$|12, 12, 12|

These quotient maps are surjective, kill the local signs and have distinct kernels. The sum of the ranks is $62=|\operatorname{Gal}(L/\mathbb Q)|-1$. To see exhaustiveness explicitly, the four order-three quotients are the lines in a two-dimensional cubic space. The order-seven quotient is unique. Pairing it with any order-three quotient gives the four kernels of index 21.

In a cyclic quotient field $A$ of degree $d$, choose an odd $a$ mapping to 1 in $\mathbb Z/d$. Use the norm from $\mathbb Q(\zeta_f)^+$ to $A$ of
$$
 E_a=\zeta_f^{(1-a)/2}(1-\zeta_f^a)/(1-\zeta_f).
$$
It is a unit since $a$ is prime to $f$. Its sign bits are the sums of $\lfloor ai/f\rfloor$ over the fibers of the quotient map on $1\le i<f/2$ prime to $f$. Apply $\prod_{p\mid d}(1-\sigma^{d/p})$ to this unit, where $\sigma$ is a generator, and take all translates. The checker uses the corresponding differences of sign words. This retains exactly characters of exact order $d$. The projected units have norm one over every maximal proper subfield. The table shows full rank $\varphi(d)$ for each such component. On pulling the signatures up to $L$ the components are disjoint since the group has odd order, so these and the constant sign of $-1$ realize all 63 signatures.

### Why these signatures suffice for the class number

Here are details of the relative regulator argument for $d=21$ as well as prime $d$. For a divisor $m$ of $d$, write $A_m$ for the subfield of degree $m$ and $R_m,h_m$ for its regulator and ordinary class number. In the $d$ log coordinates form the vector $b$ of sums of $\log|1-\zeta_f^i|$ over the same fibers, taking one exponent per sign pair. Differences of shifts are the logs of the normed sine units. On the exact-order-$d$ real subspace convolution by $b$ has absolute determinant
$$
 \prod_{\operatorname{ord}\chi=d}\frac{\sqrt f}{2}|L(1,\chi)|
 = \prod_{m\mid d} (h_m R_m)^{\mu(d/m)} .
$$
The first formula is the primitive even character log-sine identity. The second follows by Möbius cancellation of the analytic class number formulas at all the subfields and the conductor-discriminant formula. The trivial character cancels and every remaining conductor equals $f$. No imprimitive Euler factors are dropped.

For precision about powers of two, the covolume of the integral exact-order lattice is 1 up to factors whose squares are ratios of odd integers. Indeed it is the orthogonal direct summand of $\mathbb Z^d$ after inverting $d$, with unimodular dot product at two. The image of the integral lattice under the product of differences above and another generator difference has odd index in that lattice. On exact-order characters each factor has odd determinant in absolute value on the rational component, by norms of $1$ minus nontrivial roots of odd order. On lower-order characters the product is zero. Thus the determinant displayed above gives the covolume of the generated unit logs, up to the same harmless factors.

For the full lattice of unit logs in this component the corresponding covolume is $\prod_{m\mid d}R_m^{\mu(d/m)}$ up to such factors. Indeed the lattice in each $A_m$ has covolume $\sqrt m R_m$. It splits into the exact-order pieces up to odd index by the averaging projectors, whose denominators divide $d$. A lower-field log lattice, repeated in its $d/m$ copies, is the invariant lattice up to odd index by the norm and extension identity, and the Euclidean rescaling contributes only powers of $\sqrt{d/m}$. Multiplicative Möbius inversion gives the asserted expression. All square-root factors combined in the final index are rational with odd numerator and denominator.

It follows that the 2-part of the relative unit index is that of $\prod_{m\mid d}h_m^{\mu(d/m)}$. The computed signs imply that this index is odd. In detail, the group of units of norm one to every maximal subfield has no torsion as these norm degrees are odd, and its log lattice has odd index in the full exact-order lattice by the same product of differences. Thus the independent sign bits detect a full basis modulo squares there. For class groups, extension and norm identify the 2-primary group in a subfield with the corresponding invariant part. The class number product therefore measures exactly the size of the exact-order-$d$ 2-primary component. This proves its vanishing. Taking all quotients in the table kills all components of $C_L$, including the trivial one since $\mathbb Q$ has class number one.

## 3. The simultaneous residue test

In $L$ there are three primes above 3, seven above 7, and three above 43. At 3 the decomposition group is generated by the simultaneous exponent $(1,1)$. At 7 it contains the entire first factor and the order-three subgroup of the second factor, since 7 has discrete log 35 modulo 43. At 43 it is the second factor since $43=1\bmod7$. In particular $J$ fixes all primes over 7. The two other place sets are the regular cubic actions given by the linear forms $(1,2)$ modulo three and $(1,0)$ modulo three. Their restrictions to $J$ have distinct kernels. A nontrivial character of one cannot occur in the other. As residue evaluation is equivariant, surjectivity onto each moving projection gives simultaneous surjectivity.

For the primes above 3 use the normed $E_5$ for $f=301$, $d=3$, weights $(1,2)$, and for 43 use $E_3$ in the real field of conductor 7. Each prime splits completely in the corresponding cubic and has one extension per place to $L$ with odd residue degree. The translates of the unit differences give ranks 2 and 2, proving hypothesis 2.

The checker computes the characters in $\mathbb F_q[Z]/\Phi_f$ for each indicated prime $q$. It multiplies the sums $\sum_{j=-(a-1)/2}^{(a-1)/2}Z^{ij}$ over a fiber and raises the product to $(q-1)/2$. The values before powering lie in $\mathbb F_q$ at each geometric root since $q$ splits in the quotient field. The program checks the squares of the results equal one and counts the distinct products of translates of their differences. Polynomial equality detects all embeddings since $q\nmid f$. This proves the claim.

## 4. A control showing why the subgroup matters

The analogous conclusion for $A=G[7]$ is false. The seven primes over 7 form a regular $A$-set. Their complete unit residue rank on the moving part is only 3 of 6. To see completeness, norm from $L$ to its cyclic degree-seven field $B$ of conductor 43. Each prime over 7 in $B$ has a unique extension with odd ramification and residue degrees. Thus the quadratic residue bit of a unit upstairs equals that of its norm downstairs. Conversely extension preserves the bit. The normed $E_3$ in $B$ has translates whose differences generate the moving units modulo squares by the signature calculation. Their residue rank is three by the same finite check. Primes over 3 and 43 are fixed by $A$.

In fact there are at least three independent ordinary unramified quadratic characters upstairs on the moving part for $A$. Choose a moving valuation vector over 7 orthogonal to every unit residue row. There is a totally positive element of $L$ with exactly those parities and zero parities elsewhere by odd class number and full unit signs. Its square class is unique by the same facts, so the choice in square classes is linear and equivariant. Hilbert reciprocity forces its dyadic digit to pair trivially with the digits of all units by the [unit pairing formula](orbit-ambiguity.md#2-reciprocity-with-extra-variables). Unit digits span the dyadic algebra since the trace Gram matrix on units is the sign Gram matrix, which is nonsingular by full signs. Hence the character is unramified at two. Extending to $K$ kills the odd valuation parities at 7 by the extra ramification factor two. The class remains unramified everywhere else and split at infinity. Restriction is injective on this moving space since the classes killed by $K/L$ have trivial Galois action by abelianity. Moreover $A$ is contained in the decomposition group at two in $K$, so these moving characters all split at the dyadic places by equivariance. A method relying on ordinary-class vanishing or only additional splitting at two on the order-seven component would encounter this obstruction.

Run `python3 -B arithmetic-903.py` with Python 3.10+ and SymPy and leave assertions enabled. The class and regulator arguments are on paper.
