# Four ways of closing a strip

**Proposed formulas for independent review.** We use the integer-relation classification in [Theorem A](manuscript.md) for general minimum orders. The matrix decompositions do not require it. The programs below check small cases directly. Heavy use of Astra contributed to the proofs and calculations.

Fix $k\ge3$ rows. Vary the number of columns $2l$ through even values starting at four. The recurrence variable in this note is **half the number of columns**. The diagrams below describe perfect matchings of grids with additional wrap edges. Reversal means that the final column meets the first in reverse row order.

| Within a column | Join the ends directly | Join after reversing rows |
|---|---|---|
| Path | Cylinder | Möbius strip |
| Cycle | Torus | Klein bottle with row reversal $i\mapsto k+1-i$ |

For even $k$ there is a different reflection fixing two rows. It is outside the Klein bottle claim here. We also leave odd numbers of columns outside these formulas.

## 1. The orders

For any $q\ge2$, put $h=\lfloor(q-1)/2\rfloor$. Let $J(q,t)$ start at $(2t+1)^h$. If $7\mid q$ replace one factor $(2t+1)^3$ by $(2t+1)^3-(2t)^3$. If $30\mid q$ replace one factor $(2t+1)^5$ by $(4t+1)(16t^2+6t+1)$. This counts distinct products on the grid of denominator $q$ with exponents from $-t$ to $t$, by [the box count](manuscript.md#4-counting-ordered-tuples-on-rectangles).

* **Cylinder.** The order is $J(k+1,1)$, as in the [full transfer note](spectrum.md).
* **Möbius strip.** Start at $2^{\lfloor k/2\rfloor}$. Multiply by $7/8$ if $7\mid k+1$ and by $3/4$ if $30\mid k+1$. The first test uses 7 because we observe only even lengths.
* **Klein bottle.** For odd $k$ start at $2^{(k-1)/2}$ and multiply by $15/16$ if $15\mid k$. For $k=4a$ use $3^a$. For $k=4a+2$ use $2\cdot3^a$, multiplied by $19/27$ if $7\mid(2a+1)$.
* **Torus, odd $k$.** Use $3^{(k-1)/2}$, multiplied by $65/81$ if $15\mid k$.
* **Torus, $k=4a$.** Use $(5^a+1)/2+3J(2a,2)-1$.
* **Torus, $k=4a+2$.** Put $q=2a+1$. The order is $A+P-I$, with the following entries.

| Term | Ordinary value | Exception |
|---|---:|---:|
| $A$ | $(3\cdot5^a+1)/2$ | $147\cdot5^{a-3}$ if $7\mid q$ |
| $P$ | $5^a$ | $369\cdot5^{a-4}$ if $15\mid q$ |
| $I$ | 0 | 1 for 7 only, 2 for 15 only, 5 for both, testing divisibility of $q$ |

### Direct checks

| Rows | Cylinder | Möbius | Torus | Klein |
|---:|---:|---:|---:|---:|
| 3 | 3 | 2 | 3 | 2 |
| 4 | 9 | 4 | 5 | 3 |
| 5 | 9 | 4 | 9 | 4 |
| 6 | 19 | 7 | 13 | 6 |
| 7 | 27 | 8 | 27 | 8 |
| 8 | 81 | 16 | 27 | 9 |
| 9 | 81 | 16 | 81 | 16 |

The [checker](surfaces.js) computes traces directly from frontier masks. It includes both possibilities for a vertical wrap edge on the cycle. Modular Hankel ranks give lower bounds. They test the formulas without using trigonometric evaluations. The tests here stop well before the first interaction between the exceptional divisors on the torus.

## 2. Factoring two transfer steps

Use subset states as in [the transfer note](spectrum.md). Let $X$ complement the occupied set. Let $E$ remove disjoint pairs of neighboring occupied rows, summing over all ways including no removal. One column has matrix $T=EX$ with input states written as column vectors. Since $XEX=E^\mathsf{T}$, we have $T^2=EE^\mathsf{T}$. The counts in the table are $\operatorname{tr}(T^{2l})$ or $\operatorname{tr}(RT^{2l})$ for the row-reversal permutation $R$.

Identify each subset with the exterior product of its row basis vectors in increasing order, orthonormally. Write $a_i$ for contraction with row $i$. On states of parity $p$ (cardinality modulo 2), $E$ is the exponential of

$$
\sum_{i=1}^{k-1}a_{i+1}a_i
\quad\text{plus, for the cycle,}\quad
(-1)^p a_k a_1
$$

inside the exponential. Adjacent removal has positive sign. Endpoint removal on a set of size $d$ picks up $(-1)^{d-2}$, canceled by the displayed sign. Pair removals commute, vanish on overlap and square to zero, giving the stated expansion. The restriction to a parity sector is made on $E$ and $T^2$, even when $T$ interchanges sectors.

The corresponding real skew matrix $J$ has ones just above the diagonal and, for cycles, entry $(-1)^p$ at $(1,k)$. Its lower half follows by skew symmetry. Row reversal $P_0$ on the one-particle space sends $J$ to $-J$ by conjugation.

Decompose orthogonally into planes with skew blocks of strengths $w>0$ and a null space. This can be done respecting reversal. On each positive eigenspace of $-J^2$ choose the reversal-even vectors of an orthonormal basis for its even part and pair them with their images under $J/w$. The latter form an orthonormal basis of the odd part, because $J/w$ is invertible and anticommutes with reversal. Thus reversal acts on each plane with determinant $-1$ and trace zero.

In the two-dimensional even exterior space of a plane, $E$ is a shear with off-diagonal entry $\pm w$. The eigenvalues of $EE^\mathsf T$ are $c^{\pm2}$ for $c-c^{-1}=w$, $c>1$. On its two singly occupied states it is the identity. Null modes may be vacant or occupied, each with eigenvalue one. These facts follow by changing the orthonormal basis in the contraction formula. The plane operators have even degree so there is no sign in their tensor product. Restrict the result to total parity $p$ when appropriate.

### What the twist removes

In exterior degree $d$ the actual unsigned reversal is $(-1)^{d(d-1)/2}$ times the exterior action of $P_0$. If even one plane is singly occupied, its two choices cancel in the twisted trace. They have the same degree and eigenvalue, and opposite reversal signs. With all planes evenly occupied and either zero or one occupied null mode, $d=2b$ or $2b+1$ for $b$ fully occupied planes. The prefactor $(-1)^b$ cancels the product of the $b$ determinants. Only the sign on the null mode remains. This argument applies to the whole tensor space of even plane states, even though the shears mix degrees.

### Mode lists

We give the arguments $u$ with $w=2\cos(\pi u)$, including possible $u=0$. Let $I_q$ consist of $j/q$ with $1\le j<q/2$. Let $O_q$ be its sublist with odd numerator $j$ before reduction.

| Rows | Sector | Plane list, with repetitions | Null signs under reversal |
|---|---|---|---|
| Path | Both | $I_{k+1}$ | One $+$ for odd $k$, otherwise none |
| Odd cycle | Either | $O_{2k}$ | One $+$ |
| Cycle $4a$ | Even | $O_k$ twice | None |
| Cycle $4a$ | Odd | $I_{2a}$ twice and 0 once | $+,-$ |
| Cycle $4a+2$ | Even | $I_{2a+1}$ twice and 0 once | None |
| Cycle $4a+2$ | Odd | $O_k$ twice | $+,-$ |

For the path these are the usual sine eigenvectors after conjugation by successive powers of $i$. The null vector for odd $k$ has entries $1,0,1,\ldots,1$. On a cycle take the imaginary magnitudes $2|\sin\theta|$ once per conjugate pair using $e^{ik\theta}=-1$ for even parity and $+1$ for odd parity. The possible null vectors are constant and alternating, with the indicated signs. For example at odd $k$ the alternating vector occurs in the even sector and the constant vector in the odd one.

For the path the twisted trace therefore keeps just the corners, up to a fixed positive multiplicity. On odd cycles both parity sectors give the same list. On even cycles only the even sector contributes to the twisted trace, since the odd sector requires one occupied null mode whose two choices cancel. Each surviving product contributes positively.

## 3. From mode lists to orders

We need a small supplement to Theorem A. The extra factor $c(0)=1+\sqrt2$ is independent of **all** positive rational-argument factors in the half interval. To see this, use $N$ equal to the support denominator as in the manuscript. The added radicand is rational, so the partner argument still works for each supported nonzero index. If an index $i$ chosen to exclude an excessive prime power has only zero as its partner, then $8d_i$ is a square in the cyclotomic field. Such an index has order greater than six, so an automorphism carries $d_i$ to a distinct conjugate. Multiplying the two squares and dividing by 64 gives an ordinary distinct partner. This covers the 2-part as well. The modulus proof thus still applies, since it needs a partner only for the primes or powers being excluded.

The square class of 8 is fixed by Galois, so it cannot meet a good orbit of size at least three. The two-element exceptional orders are still separated by the odd-valuation comparison in the manuscript, since 8 has zero valuation at the odd primes used there. In the squared residual relation $c(0)^2=3+2\sqrt2$ lies in a quadratic extension. The seventh field still splits off by coprime degrees. Extend the exponent-31 automorphism of $\mathbb Q(\zeta_{60})$ by exponent 31 on $\zeta_{120}$, which fixes $\sqrt2$. The same removal of sixths and fourths works (7 is unramified in this larger field). Finally all squares of the remaining thirtieth and third factors are fixed by exponent 31 on $\zeta_{60}$. They belong to $\mathbb Q(\zeta_{30})=\mathbb Q(\zeta_{15})$, which is unramified at 2. Flipping $\sqrt2$ then forces the exponent at zero to vanish.

For untwisted counts a plane gives exponents $-1,0,1$ on $c^2$. For twisted counts it gives $-1,1$. Repeated planes add exponents. Every nonzero coefficient in these trace expansions is positive after the cancellations above. Distinct products count the order by the simple-pole argument.

* On a path this gives the two formulas in Section 1. On $O_{2k}$ for odd $k$, only the four-term relation survives, exactly when $15\mid k$. Subtract $2^4$ from $3^4$ for the untwisted block and one from $2^4$ for the twisted block.
* For the twisted even cycle each repeated pair gives $-2,0,2$. At $4a$ there are no relations on its list. At $4a+2$ the extra argument zero gives two choices and the sevenths, if present, reduce 27 possibilities to 19 after dividing exponents by two.
* For an untwisted even cycle write $A$ for the number from the even sector and $P$ for the odd sector. A repeated pair now gives integers from $-2$ to 2. Null modes in the odd sector permit all plane configurations. In the even sector, with no null modes, the exponent sum must be congruent to the number of planes modulo 2. Indeed each plane has odd occupancy exactly for exponent zero before pairing.
* At $4a$ the even sector has $(5^a+1)/2$ even-sum vectors on $O_k$. The odd sector gives $3J(2a,2)$. The lists share only the product one because every reduced denominator from $O_k$ is divisible by four, appears in no relation and is missing from the other sector.
* At $4a+2$ the odd sector gives $5^a$ with a possible replacement $5^4\mapsto5^4-4^4$ from the four-term relation. The even sector requires odd sum. Without sevenths this gives $(3\cdot5^a+1)/2$. With sevenths the triple box has $125-64=61$ images. Of these $125-2\cdot64+27=24$ are singletons by excluding predecessors and successors, with both counted on the inner box. Twelve have each sum parity. Indeed the alternating sum over the box is 1, over either shifted intersection zero and over the inner box $-1$. All 37 other images admit both parities. Thus each assignment outside the triple permits $37+12=49$ images, giving $147\cdot5^{a-3}$.
* Finally compare the two sectors at $4a+2$. Their reduced denominators are disjoint, odd in the even sector and even in the odd sector, apart from the separate argument zero. Theorem A permits a common product other than one only via the shared third of the two thirtieth identities. If $15\mid q$ the possible common products are $c(1/3)^{2e}$ for $-2\le e\le2$, since the even sector uses the third twice, and the odd sector can realize every such exponent via a thirtieth ratio. Without sevenths only odd $e$ work by the parity restriction. With sevenths both parities are available even for the identity product on those three coordinates. If $15\nmid q$, only $e=0$ can occur and again this requires sevenths. This gives exactly $I$.

### Independent finite counts at exceptional widths

The [second checker](surface-products.js) starts from the mode lists and reduces the products in a finite field. It checks the following cases without needing completeness of Theorem A. The column for the single list at odd width appears under $P$.

| Rows | Prime | $A$ | $P$ | Intersection | Torus | Klein |
|---:|---:|---:|---:|---:|---:|---:|
| 14 | 50,000,063 | 147 | 125 | 1 | 271 | 38 |
| 15 | 50,000,131 | — | 1,755 | — | 1,755 | 120 |
| 30 | 50,000,131 | 117,188 | 46,125 | 2 | 163,311 | 4,374 |

For even $k$ in this table take a primitive $k$th root $z$ modulo the prime. The even sector uses the even indices $j$ including zero, the odd sector the odd ones, each with $0\le j<k/2$. For odd $k$ use a primitive $2k$th root and odd indices below $k$. The two powers $c^{\pm2}$ are the roots of $T^2-(4+z^j+z^{-j})T+1$. The field has a quadratic extension obtained by adjoining a square root of $-1$. Both roots can be computed there. As in the [tree certificate](grid-trees.md#direct-certificates), reduction of all the algebraic integers can be made coherently. Here the exponent sets are invariant under reversing the sign of any one exponent, including the parity constraint, so the choice of root is immaterial.

The reduced union size is a lower bound on the true union size. For an upper bound, impose just the known seventh and thirtieth identities in the preceding count, treating the other generators as independent formal variables. Specializing them to actual numbers can only identify further products. Both bounds agree for each union and each individual list. This also certifies the displayed intersections. These tests check the count **given** the mode lists. They use a different starting point from the direct checks at small widths.

## 4. Multiplicity and a second spectral invariant

Return to the original **path** matrix $T_k$ at all lengths. The [spectrum note](spectrum.md) counts distinct eigenvalues. Here is a compact way to recover every multiplicity without enumerating all $2^k$ states. It uses the same proposed classification.

For a magnitude use a pair $(M,D)$ giving its total multiplicity and the absolute difference of its two sign multiplicities. Within a block, combine exponent vectors in $\{-1,0,1\}$ with equal product. Sum $2^{\#\text{zeros}}$ over the vectors for $M$. For $D$ take the absolute value after summing the product of the exponent entries, except that for odd width the global difference vanishes. The following table gives the local distributions with the number of magnitudes in each class in the final coordinate.

| Block, used once when present | Triples (M, D, frequency) |
|---|---|
| Each untouched position | (1,1,2), (2,0,1) |
| Sevenths | (1,1,6), (2,0,6), (6,0,6), (10,0,1) |
| Thirtieths with the shared third | (1,0,18), (2,0,28), (4,0,8), (6,0,24), (10,0,6), (14,0,8), (16,0,8), (24,0,4), (32,0,8), (35,0,2), (52,0,1) |
| Extra for odd width | (2,0,1) |

Multiply triples componentwise across blocks. Each final triple gives the indicated number of magnitude classes, each contributing multiplicities $(M+D)/2$ and $(M-D)/2$ with zero omitted. This recovers the histogram. The thirtieth block always occurs at odd width, so its local difference can be set to zero. The blocks must be disjoint. Use all three seventh positions or all five thirtieth positions in place of that many untouched positions.

For example at width six there are six simple eigenvalues, twelve more simple eigenvalues from the (2,0) class, twelve of multiplicity three and two of multiplicity five. Their total dimension is 64. The space of real matrices commuting with $T_k$ has dimension equal to the sum of squared eigenvalue multiplicities by orthogonal diagonalization, hence 176 at width six. In general its dimension is half the sum of the products of the following local quantities, taking one product for each column.

| Block | Sum of M² | Sum of D² |
|---|---:|---:|
| Untouched position | 6 | 2 |
| Sevenths | 346 | 6 |
| Thirtieths with third | 20,988 | 0 |
| Extra for odd width | 4 | 0 |

The entries follow by enumerating the two maps in the [box count](manuscript.md#4-counting-ordered-tuples-on-rectangles) on 27 and 243 inputs. For a tensor power replace the local weights and exponent ranges by those in [the spectrum proof](spectrum.md#3-counting-the-distinct-eigenvalues). The same componentwise multiplication works with the extra odd-width factor changed to $(2^t,0,1)$.

## Replay and scope

Run `node dominoes/surfaces.js` and `node dominoes/surface-products.js` with Node.js 18 or newer. The first test uses the first even length four to avoid conventions about parallel edges at length two. All four rank columns agreed for rows 3 through 9. The second checks the exceptional cycle products and the multiplicity table. The general formulas need external checking, especially the intersection of the two sectors and the action of unsigned reversal. For prior exact enumeration on twisted surfaces see W. T. Lu and F. Y. Wu, *Dimer statistics on the Möbius strip and the Klein bottle* (1999). Our question here concerns the minimum recurrence order after grouping equal products. The boundary conditions matter when comparing with existing statistical mechanics results. We do not claim priority for any product formula or its spectral interpretation.
