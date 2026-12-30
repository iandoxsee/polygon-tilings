# A relative unit index for squarefree conductors

**Computer-assisted proof draft for independent review.** Consider $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$ with coprime nonzero integers $P,Q$, distinct roots and nontorsion root ratio. A witness first divides at the indicated index, lies outside $P^2-4Q$ and occurs to odd order.

**Claim.** For each $N=1155,1365,1995,2145$, every such sequence has a witness at every index
$$
 2^a\prod_{\ell\mid N}\ell^{b_\ell},\qquad a\ge0,\quad b_\ell\ge1,
$$
where the product runs over primes.

![At 1155 two triples require only 160 independent unit classes during descent](orbit_index.svg)

At four or more odd prime factors the customary full circular unit index contains an extra power of two. Even a favorable class number cannot rescue the [full unit test](composite-halves.md). We force the relevant square classes to move under a single odd group. **The extra power of two disappears on this part.** The index lemma permits any number of factors. Ranks and local tests still need verification in each application.

## 1. A relative regulator

Let $N$ be odd and squarefree, $K=\mathbb Q(\zeta_N)^+$, $G=(\mathbb Z/N)^\times/\{\pm1\}$ and $d=|G|$. Choose $q\mid N$ prime and a multiplier $\gamma$ of odd order $H>1$ in the full residue group modulo $N$, equal to one modulo $N/q$. Put $k=K^{\langle\gamma\rangle}$. Write $E_F$ for units modulo torsion, $R_F$ for the regulator, $h_F$ for the ordinary class number, and $E^-=\ker(N_{K/k}:E_K\to E_k)$.

Take representatives $x$ modulo $q$ for the cosets of $\langle-1,\gamma\rangle$. For each $f\mid N$ divisible by $q$, use every residue $a$ modulo $f$ with

* $a\bmod q=x\gamma^j$ for some such $x$ and $0\le j<H-1$,
* $a\bmod\ell$ nonzero and different from $-1$ for every prime $\ell\mid f/q$.

With $h$ an odd positive lift of $\gamma\bmod f$, take
$$
 C_{f,a}=\zeta_f^{a(1-h)/2}\frac{1-\zeta_f^{ah}}{1-\zeta_f^a}.
$$
These are real units by conjugation and equality of numerator and denominator ideals. Their norms to $k$ are one by telescoping since $h^H\equiv1\bmod 2f$. Write $C^-$ for their span in $E^-$.

**Lemma.** There are $d-d/H$ units in the list, and
$$
 [E^-:C^-]=[E_k:N_{K/k}E_K]\,h_K/h_k .
$$
The first factor on the right is odd.

**Proof.** Let $M$ be the lattice of integer vectors on $G$ summing to zero on each $\gamma$-orbit. Write $e_{f,a}$ for the sum of coordinate vectors above $a$ modulo sign at conductor $f$. The vectors $(\gamma-1)e_{f,a}$ form an integral basis of $M$. Indeed, use $x\gamma^j$ for $0\le j<H$ to fix signs at $q$ and let the other coordinates vary independently. At $q$ the consecutive differences along each cycle give a basis of its zero-sum lattice. At each other prime take the all-ones vector and all singleton vectors except the one at $-1$. This is a unimodular basis. Their tensor products are precisely the indicated vectors, with an all-ones coordinate when $\ell\nmid f$.

Index logarithms by inverse embeddings $t^{-1}$, $t\in G$. Apply Fourier rows $\chi$ nontrivial on $\gamma$ to both sets of columns, using $\sum_t\chi(t)v_t$. All such characters have primitive conductor $f_\chi$ divisible by $q$. Both entries vanish unless $f_\chi\mid f$. Otherwise the integer column has entry
$$
 |\ker(G\to G_f)|\,\chi(a)(\chi(\gamma)-1)
$$
where $G_f$ is the real group at $f$. The logarithm column has this same entry times
$$
 \sum_{u\in G_f}\overline{\chi}(u)\log|1-\zeta_f^u|.
$$
Substitute $u=t^{-1}a$ in the denominator and $u=t^{-1}a h$ in the numerator.

Group rows by $f_\chi$ and columns by $f$, in increasing order. The matrices are block triangular with square diagonal blocks. At $q$ there are $(q-1)(1-1/H)/2$ characters nontrivial on $\gamma$ of either prescribed parity, since the quotient by $\langle\gamma\rangle$ still contains $-1$ of order two. Each further active prime $\ell$ contributes $\ell-2$ nontrivial characters, and evenness specifies the parity at $q$. These counts match the column counts. Only the primitive Fourier sums on the diagonal affect the determinant ratio.

Their absolute values are $\sqrt{f_\chi}|L(1,\chi)|/2$ by the even primitive character formula. Their product is $h_K R_K/(h_k R_k)$ by the conductor-discriminant and analytic class number formulas, since these are exactly the characters of $K$ missing from $k$. The factors of two from pairing opposite residues cancel those in the totally real class number formulas. See Washington, *Introduction to Cyclotomic Fields*, Chapters 3–4 and 8, for the classical formulas. This computes the covolume of $\log C^-$ relative to $M$.

Finally the sum-on-fibers map from the integer augmentation lattice of $G$ onto that of $G/\langle\gamma\rangle$ is surjective with kernel $M$. On logarithms it induces the norm. Taking bases of the kernel and lifting bases of the image gives
$$
 R_K=\operatorname{covol}_M(\log E^-)\,[E_k:N_{K/k}E_K] R_k.
$$
The norm image contains the $H$th powers. Dividing the two covolumes proves the lemma.

## 2. The square test

Use the [dyadic digit and real sign maps](half.md#the-field-and-the-initial-test) $(L,\mathrm{sgn})$. Here $L$ denotes the additive digit, distinct from the Dirichlet value above. A square class is moving if the sum of its $H$ translates vanishes.

**Corollary.** If the digit and sign columns of the displayed units have joint binary rank $d-d/H$, then every moving square class with even valuations is represented by these units modulo squares and is determined by its digit and signs.

Indeed a product of these norm-one units square modulo torsion is square, since $-1$ has norm $-1$ and the field is real. Full rank implies odd index in $E^-$, so $h_K/h_k$ has trivial two-part. On the two-primary ideal class groups, extension and norm compose to multiplication by $H$ downstairs and to the orbit sum upstairs. Extension is thus injective, and equality of orders makes it surjective. Hence there are no moving ideal classes of order two. The square root ideal of an element of even valuations representing a moving class is principal, so we can discard a square and retain a unit. Its class is a difference of conjugate units, since $1+\sum_{j=0}^{H-1}X^j$ is divisible by $1-X$ over $\mathbb F_2$ and acts as the identity on moving classes. Such differences have norm one, proving the assertion.

## 3. Four supports

Use $\eta_i=\zeta_N^i+\zeta_N^{-i}$ and $D_i=P^2-2Q-sQ\eta_i$ with $s=1$ at $N$ and $s=-1$ at $2N$. At a failure all valuations of $D_i$ are even. Indeed at a prime $\ell\mid N$ the reduced root of unity would have order $N/\ell>\ell+1$ and rational trace, which is impossible. Away from $N$ use the [separable norm argument](composite-halves.md). This also shows that $D_i$ is a dyadic unit. Put $z=s(P^2/Q-2)$.

Use the lemma twice, first with $\gamma=\tau$ of order three, then with $\gamma=b$ of order $H_b$. Each multiplier varies at only one prime, indicated by the respective subscript on $q$. Entries in the last two columns are digit rank / joint rank. The latter equals the required dimension in all eight tests.

| $N$ | $d$ | $\tau$ | $q_\tau$ | $b$ | $q_b$ | $H_b$ | $\tau$ ranks | $b$ ranks |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1155 | 240 | 331 | 7 | 421 | 11 | 5 | 144 / 160 | 176 / 192 |
| 1365 | 288 | 211 | 13 | 781 | 7 | 3 | 172 / 192 | 172 / 192 |
| 1995 | 432 | 106 | 19 | 631 | 19 | 9 | 288 / 288 | 368 / 384 |
| 2145 | 480 | 991 | 13 | 196 | 11 | 5 | 308 / 320 | 384 / 384 |

Take the six branches with indices $I=\{\tau^j,b\tau^j:0\le j<3\}$. Use the following twists and centers, as in [the prime case](orbits.md#2-constructing-the-cover).

| Condition | $\lambda_i$ | Center | Output code |
|---|---|---|---|
| $4\mid Q$ | 1 | $\infty$ | infinity |
| $2\mid P$ | 1 | matching $\pm2\bmod8$ | 0 |
| $P,Q$ odd | $1+c\eta_i$ with $c=\pm1$ congruent to $sQ\bmod4$ | $-c$ | $c$ |

These $\lambda_i$ are units by the cyclotomic factorizations, since $N$ and $N/\gcd(N,3)$ each have at least two prime divisors. For each row $L(D_i/\lambda_i)$ is independent of $i$ by reduction modulo four. At $Q\equiv2\bmod4$ take $\lambda_i=1$ instead and the digit up to a constant is $\eta_i^2$. Try all negative sign prefixes for $D_1$ in decreasing order of traces. Complementing them accounts for suffixes without changing ratios. For each $\gamma=\tau,b$ the ratio of $D_1/\lambda_1$ to its $\gamma$-translate is moving with even valuations, so its digit and signs must be in the corresponding span.

The [calculation](orbit_index.txt) leaves no prefixes for $Q\equiv2\bmod4$ (initial code 2). For the displayed rows every surviving prefix gives zero digit and signs on both ratios. By the corollary both are squares. Thus all six $D_i/\lambda_i$ have the same class. Their product gives a point $A$ on
$$
 Z^2=u\prod_{i\in I}(z-\eta_i),\qquad u=\prod_{i\in I}\lambda_i.
$$
The center gives a point $C$ by the same twist, the squares $2+\eta_i$ and the square ratios $(2-\eta_i)/(2-\eta_1)$. Both points are fixed under $\tau$, since their abscissas are fixed and an odd group cannot exchange two sheets. The center cannot equal $z$ by nondegeneracy.

## 4. Keeping the classes moving at every step

Apply [the genus-two descent](orbits.md#4-why-the-class-group-cannot-reappear-during-halving) to $[A-C]$. Two modifications matter.

1. A trace difference may fail to be a unit only over $q_\tau$ or $q_b$. Indeed the factors involve $1-\zeta_N^{i\pm j}$. All indices agree at the remaining primes, so only the difference of indices can give prime-power order, and only at an active prime. At either possible collision every place is fixed by $\tau$. This follows from inertia at $q_\tau$. When $q_b\ne q_\tau$, the program verifies $\tau\equiv\pm q_b^j\bmod N/q_b$ for some $j$, the decomposition-group condition at $q_b$. By the two odd orbits argument, every coordinate of the Kummer image of a fixed class is moving under $\tau$, so its valuation is even at these fixed places as well. Elsewhere the roots are separated and the usual parity proof applies.
2. The digits alone can have deficient rank. In the odd model take five copies of the $\tau$ unit list, one per finite root. Alongside their digits record the forbidden signs at each embedding. For roots ordered increasingly these are the sign of slot one and sums of signs in slots $(2,3)$ and $(4,5)$. They vanish for every actual Kummer image. This combined matrix has rank $5(d-d/3)$ in every row. Hence zero digits on a fixed class imply all five coordinates square by §2, supplying a global fixed half.

The remaining [local proof](local-audit.md) uses only unramified dyadic fields and separated roots there. With $h_2$ places over two the local two-torsion columns contribute $4h_2$ new dimensions, and the tangent columns attain $2d-4h_2$. Center columns have rank $h_2-1$ modulo the preceding columns, excluding mixed signs in the deep case. The test vector of [§6 of the descent](orbits.md) is excluded at every applicable depth. The output distinguishes a failed binary quadratic (AS), failure of local divisibility (local), and failure of the joint digit and sign test (matrix). For even $P$ the two possible centers agree modulo four, so their recorded digits and reduced tangents coincide. The shallow case is then impossible by the choice of center. Code 3 is an unused additional test at zero.

This excludes failure at $N$ and $2N$. For arbitrary exponents [sample](index-reduction.md) at the index divided by $N$ or $2N$ according to parity. Every prime of this stride divides the base, so a witness transfers with its valuation.

## Checks and limits

Run `python3 orbit_index.py` with Python 3.10 or later. The [program](orbit_index.py) uses the trace power basis of the real cyclotomic field modulo two. For $C_{f,a}$ the sign bit at $j$ is $\lfloor jah/f\rfloor-\lfloor ja/f\rfloor\bmod2$ by the sine quotient. Its digit is the sum of $\eta_{iaN/(2f)}$ for odd $1\le i<h$, divided by $\eta_{haN/(2f)}$, halving indices modulo $N$. Indeed $L(1-X)=X/(1-X)$ modulo two for a root of unity $X$ of odd order greater than one. Subtract the two such terms and sum the geometric series. Randomly chosen tangent columns only exhibit a provable rank, with a fixed seed. An inconclusive row fails an assertion. See also the [second implementation](audit-orbit_index.md).

The [Lean checks](orbit-lean.md) cover abstract implications. The regulator, arithmetic realization, local geometry and numerical ranks still require independent review. No general claim about all four-prime supports follows from these examples. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, computation and writing.
