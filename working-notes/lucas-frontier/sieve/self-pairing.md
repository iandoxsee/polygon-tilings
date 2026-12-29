# Pairing the sign pattern with itself

**Proof draft for review.** Let $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ for coprime nonzero integers with $P^2<4Q$ and nontorsion root ratio. A witness is a prime outside the discriminant which first appears at that positive index with odd valuation. At a failure we pair a cyclotomic factor with **its own conjugates**, so we need no information on the supply of cyclotomic units.

For $n>12$ let $G=(\mathbb Z/n)^\times/\{\pm1\}$. Choose a subgroup $L$ of $G$. We use only the following condition on the quotient. If $e$ is the exponent of its odd part, some nonnegative $j$ must satisfy $2^j\equiv-1\bmod e$. This is automatic at $e=1$. There is **no condition on the orders of the cyclic factors in the 2-primary part** $T$.

Put $r=\dim_{\mathbb F_2}T/2T$ and let $s$ be the smallest power of two at least $\max(1,2r)$. The cost of the test is
$$
 B=|L|\cdot|T[s]|\le |L|s^r,\qquad T[s]=\{t\in T:t^s=1\}.
$$

**Proposed theorem.** For a fixed sequence with $Q\not\equiv2\pmod4$, all sufficiently large $n$ admitting such an $L$ with
$$
 B\le c\,\frac{\log n}{\log\log n}
$$
have a witness, where $c>0$ is sufficiently small depending on the sequence. The same conclusion holds for at least one of two fixed sequences with $Q\equiv2\pmod4$ and distinct normalized pairs $(|P|,Q)$. For **a single sequence** in the latter family the witness conclusion holds at all sufficiently large indices with **bounded** $B$, by §4. In particular, bounded rank $r$ suffices when one may take $L$ trivial.

**How to try the test.** Write $G$ in cyclic prime-power factors. Keep all the 2-primary factors. Among odd prime powers keep only those for which the order of 2 has the same positive 2-adic valuation, putting the others into $L$. Take $j$ equal to half the least common multiple of the retained orders, if any. It is an odd multiple of half each individual order and there is just one involution modulo each odd prime power. For example at $n=3\cdot11\cdot41$, the 2-primary part is $C_2\times C_8$ and the odd part is $C_5\times C_5$. With $L$ trivial, take $j=2$, $s=4$ and $B=2\cdot4=8$. This illustrates the group calculation, without evaluating the threshold.

![A cyclic quotient turns orthogonality into equal entries in opposite positions.](self-pairing.svg)

## 1. Zero autocorrelation

Use the signs $F$ and subgroup $J$ of [the first-jump proof](first-jumps.md#1-sign-vectors-supplied-by-a-failure). In $K=\mathbb Q(\zeta_n+\zeta_n^{-1})$ take $D=B_1/R_1$ with [the standard reference](class-growth.md#1-from-failure-to-unramified-classes) in the first case and $D=B_1/B'_1$ from the two sequences in the second. Here
$$
 B_i=P^2-2Q-Q(\zeta_n^i+\zeta_n^{-i}).
$$
The signature of $D$ is $F$, writing negatives as ones. At the indicated failure $|J|\ge\sqrt n/5$, and $w=\sigma_h D/D$ for each $h\in J$ is a unit congruent to one modulo four at two and has even valuation at every odd place. If an odd valuation intervenes in $D$, inertia at that prime supplies $J$. This is why we use the quotient.

Put $v(i)=F(hi)+F(i)$ on $G$. Pair $w$ with $\sigma_r w$ by quadratic Hilbert reciprocity. At odd places the symbol is one by even valuations. At two the first factor gives a split or unramified extension and the second is a unit. Thus
$$
 \sum_{i\in G}v(i)v(ri)=0\pmod2\qquad(r\in G).
$$
In $\mathbb F_2[G]$, identify a vector with $\sum_i v(i)[i]$ and use $*$ to invert the group elements. The equation is exactly $v v^*=0$. It persists under passage to any quotient by summing coefficients on the fibers.

## 2. Multiple cyclic factors

Write $G/L=A\times T$ with $A$ odd and $T=\prod_{i=1}^r C_{m_i}$ a product of cyclic groups of orders $m_i$ which are powers of two greater than one. Choose generators $z_i$. Denote the image of $v$ by $u$. For each character $\chi$ of $A$ over an algebraic closure $k$ of $\mathbb F_2$, evaluate the $A$ coordinate at $\chi$. The resulting element belongs to
$$
 k[T]=k[X_1,\ldots,X_r]/(X_i^{m_i}:1\le i\le r),\qquad X_i=1+z_i.
$$
Indeed $(1+z_i)^{m_i}=0$ and dimensions agree. In this component $u^*$ is obtained from $u$ by raising **coefficients** to $2^j$ and replacing $X_i$ by $X_i/(1+X_i)$. This uses $\chi^{-1}=\chi^{2^j}$ and $1+z_i^{-1}=X_i/(1+X_i)$.

Give $X_i$ weight $1/m_i$. In a nonzero component of $u$ let $d$ be the least weight of a monomial with nonzero coefficient in its reduced representative. The lowest-weight part of $u^*$ is obtained by the field automorphism on those coefficients alone. **If $d<1/2$, the product of the two lowest parts is nonzero.** Indeed it is nonzero in the polynomial ring over a field and has weight $2d<1$, so none of its terms can meet a truncation boundary. Higher parts cannot contribute at this weight. This contradicts $u u^*=0$. Thus $d\ge1/2$. When $r=0$ all components must be zero.

For $r>0$ let $s$ be the smallest power of two at least $2r$, and consider the subgroup $T[s]$ of elements killed by $s$. Project to $T/T[s]$. In the polynomial description the new truncation for $X_i$ is $m_i/\min(s,m_i)$. Every surviving exponent is strictly below $m_i/s$ if $m_i\ge s$, and zero otherwise. A surviving monomial would have weight strictly below $r/s\le1/2$. There are none. Characters separate the odd group algebra by Fourier inversion since $|A|$ is odd. Thus $v$ sums to zero on every coset of the inverse image $L'$ of $T[s]$ in $G$.

When $r=1$, the key implication says that the nonzero part starts at least halfway through the polynomial. Equivalently opposite coefficients of the original cyclic group element agree, since multiplication by $X_1^{m_1/2}=1+z_1^{m_1/2}$ gives zero. [Lean checks this one-variable calculation](star-lean.md). The argument for multiple variables is on paper.

## 3. Why this gives a witness

For large $n$ choose $h\in J$ outside $L'$, possible since $|L'|=B$ and $|J|\ge\sqrt n/5$. For every unit $a$,
$$
 \sum_{i\in L'\ \cup\ hL'} F(ai)=0 .
$$
The two cosets are disjoint. The [growing-signs lemma](growing-signs.md#1-the-quantitative-interval-statement) excludes this relation on choosing $2c\le c_0$ there. The two-sequence case uses the independence of the two irrational endpoints proved in [the comparison](sparse-signatures.md#3-why-the-two-exceptional-angles-are-independent). This proves the theorem.

## 4. A moving angle

For a single complex-root sequence with $Q\equiv2\pmod4$, let $n=N$ or $2N$, $N$ odd with least repeated prime $p$, and let $m=n/p$. Suppose **the group test holds at $m$ with $B$ bounded by a fixed constant**. Sampling replaces the coefficients by $V_p,Q^p$ and carries failure down to $m$ by the [repeated-prime identity](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). For bounded $p$ the theorem in §3 applies at $m$ for each of the finitely many sampled sequences.

If $p$ tends to infinity, we cannot use a fixed-angle bound. But the [moving-cutoff lemma](moving-cutoffs.md) excludes the same short relation at $m$ whenever the sampled interval takes both values. The reference at $m$ is 1. For twice odd $m$ use the complementary interval after passing to the odd conductor. Thus the sampled prefix is empty or full. This gives an alternative input to [the reflected-grid argument](reflected-grids.md).

To assemble the single-sequence conclusion, observe that a bounded cost passes to every divisor. The unit group modulo sign maps onto the smaller one. Use the image of $L$. The new odd exponent divides the old one and the new 2-rank cannot increase. For a quotient of a finite abelian 2-group the size of the subgroup killed by $s$ cannot increase, since it equals the size of the quotient by $s$th powers. Thus the test at $n$ gives the required test at $m$. With mixed odd support, the constant sampled prefix excludes the returning prime by the same norm argument as in [the moving-cutoff proof](moving-cutoffs.md#lucas-consequence), which only uses constancy at that step. The [grid argument](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) now excludes failure. For prime powers and doubles use [the prime-power result](linear.md). For squarefree $n$ use [the squarefree argument](squarefree-complete.md). When $4\mid n$ sample at the fixed prime 2 and apply §3 directly.

All arithmetic conclusions here are proposed proofs for independent review. No general bound on the smallest suitable $L$ is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research and checks.

The [quantitative moving-cutoff proof](growing-cutoffs.md) also permits $B\le c\sqrt{\log n/\log\log n}$ in this single-sequence conclusion. Indeed the cost passes to $n/p$ and $n/p\ge\sqrt n$, so the relation in §3 is short enough after adjusting $c$. For the odd-part test, there is a further [refinement using only the relevant characters](partial-characters.md).

## Why the exponent test matters

On the cyclic group of order seven, the set $\{0,1,2,4\}$ has even overlap with every translate. Each nonzero shift gives overlap two. Here the powers of two are just $1,2,4$ modulo seven. Thus zero autocorrelation alone cannot imply the odd-order vanishing used in §2. This example concerns abstract sign patterns. It does not produce a Lucas counterexample.

The [exact check](audit_self_pairing.py) enumerates all patterns up to translation to contain zero on ten small groups passing the test, plus the cyclic group of order seven. Run `python3 -B audit_self_pairing.py | diff - self-pairing.txt` for [the recorded counts](self-pairing.txt).
