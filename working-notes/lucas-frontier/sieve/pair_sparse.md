# Which short relations can the upper rows satisfy?

The two special cutoffs below come from comparing opposite slopes. More surprisingly, away from the endpoints and midpoint they account for **all upper-row dependencies of bounded length** once both primes are sufficiently large. This limits one approach to the simultaneous system. The result concerns the original upper rows alone. It allows the multipliers to depend arbitrarily on the primes.

## Statement

Let $m=ps$ for distinct odd primes, $0\le a<m$, $b=\min(a,m-1-a)$. For units $u,j$ modulo $m$ put

$$
 B_u(j)=\left\lfloor\frac{(u-1)j+a}{m}\right\rfloor+
 \left\lfloor\frac{uj}{m}\right\rfloor+
 \left\lfloor\frac{j}{m}\right\rfloor
 \pmod 2 .
$$

All floors use the same representative of $j$. These bits are unchanged on adding $m$ to $j$ or $u$.

**Theorem.** Fix $N$ and $0<\epsilon<1/4$. For $\min(p,s)$ sufficiently large in terms of $N,\epsilon$, suppose $\epsilon m\le b\le(1/2-\epsilon)m$. A nonempty set of at most $N$ distinct unit multipliers other than 1 gives zero row sum on every unit column if and only if, for $k=2$ or $3$, it is exactly

$$
 \{1-1/k,1+1/k\}, \qquad b=\lfloor m/(k+1)\rfloor .
$$

Fractions denote residues. The proof gives no effective size threshold. Dependencies involving lower rows, those whose length grows, and sequences with one prime fixed remain outside the assertion.

## The two exact relations

Write $|z|_m=\min(z\bmod m,-z\bmod m)$. For $x=j/k$ the [reflection identity](pair_fold.md) gives

$$
 B_{1-1/k}(j)+B_{1+1/k}(j)
 =[|x|_m>b]+[|x|_m>|kx|_m].
$$

For $k=2,3$, the second bit equals $[|x|_m>m/(k+1)]$. Indeed, for $0<t<1/2$ the distance from $kt$ to the nearest integer is less than $t$ precisely when $1-t<kt<1+t$, hence $t>1/(k+1)$. Apply this with $t=|x|_m/m$. If $p,s>3$, both integers flanking $m/(k+1)$ are units, since multiplying either by $k+1$ gives $m$ plus or minus an integer from 1 to 3. Thus the displayed pair sums to zero precisely at the claimed cutoff.

**Consequence for the exceptional targets.** Already for every $p,s>3$ the quarter cutoff is impossible for both orientations. At $k=3$ the two inverse arguments $u^{-1}-1$ are $-1/4,1/2$. At each $v=p,s,m$ the corresponding upper-half bits are $[v\equiv3\bmod4]$ and 1. The three first bits add to zero and the three second bits to one. Negating both arguments complements both bits, preserving the contradiction.

## Why a sequence of short relations has a continuous limit

Suppose counterexamples to necessity exist along $\min(p,s)\to\infty$. Pass to a subsequence of fixed length $n\ge1$ with $a/m\to\rho$, where $0<\rho<1$ and $\rho\ne1/2$. Enumerate the multipliers $u_1,\ldots,u_n$. For a uniform unit $j$ consider the random point

$$
 (j,u_1j,\ldots,u_nj)/m\quad\text{in }(\mathbb R/\mathbb Z)^{n+1}.
$$

By diagonal extraction each fixed integer vector $h$ satisfies $h\cdot(1,u_1,\ldots,u_n)\equiv0\bmod m$ either eventually always or eventually never. The vectors in the first category form a saturated lattice $\Lambda$. Indeed every fixed nonzero integer is eventually invertible modulo $m$. The character averages tend to 1 on $\Lambda$ and 0 elsewhere. By Chinese remaindering each average factors over the two primes, with each factor either 1 or $-1/(r-1)$ at prime $r$, and outside the lattice at least one factor is of the latter form.

By Smith normal form the annihilator of $\Lambda$ is a connected torus, and the point distributions converge weakly to its uniform measure by approximation by trigonometric polynomials. In integer coordinates on this torus write the original coordinates as integral linear forms $P,L_1,\ldots,L_n$. Equality of integral forms means that the corresponding difference belongs to $\Lambda$, hence gives an **eventual exact congruence**. In particular $P,L_i$ are nonzero, the $L_i$ are distinct, and $K_i=L_i-P$ is nonzero since $u_i\ne1$.

With $F(z)=\lfloor z\rfloor$ the limiting identity is

$$
 \sum_i\big(F(K_i x+\rho)+F(L_i x)+F(Px)\big)=0\pmod 2. \tag{1}
$$

Here $x$ ranges over real coordinates off the jump hyperplanes. The parity is periodic since $K_i+L_i+P=2L_i$. A failure at a continuity point persists on an open ball for all sufficiently late cutoffs. That ball has positive limiting measure, contradicting the original dependence. Consequently every jump must cancel. Only parallel forms can cancel a jump along a whole hyperplane, as one sees at a generic point away from every nonparallel jump.

## The jump argument

Group the $K_i$ by primitive integral direction $V$, writing $K_i=q_iV$ with signed nonzero integers $q_i$. If $\rho$ is irrational, the jump at $Vx=-\rho/q_i$ belongs to just one shifted term and no unshifted one. Thus $\rho=A/D$ in lowest terms with $D>2$.

In one direction let $Q=\max |q_i|$. Consider all levels $Vx=h/(DQ)$ with $h$ prime to $DQ$. A shifted jump there requires $Q\mid q_i$, so only the two possible terms $\pm QV$ contribute. Their jumps occur respectively at $h\equiv-A,A\bmod D$. Each such unit class occurs because reduction of units modulo $DQ$ onto units modulo $D$ is surjective. Every unshifted term in the direction jumps at all these levels or none. The shifted jump parity must therefore be constant and nonzero. The classes $\pm A$ are distinct. Both signs must occur and $\varphi(D)=2$, so $D=3,4,6$.

For a matched pair with $t=K_i x$, the shifted sum $F(t+\rho)+F(-t+\rho)$ has the same jumps as the following expressions, modulo two.

| $D$ | Unshifted expression |
|---|---|
| 3 | $F(3t)+F(t)$ |
| 4 | $F(4t)+F(2t)$ |
| 6 | $F(6t)+F(3t)+F(2t)+F(t)$ |

Indeed the jumps are exactly the fractions with reduced denominator $D$ modulo one. Only jumps matter here. Replacing this pair and repeating proves that all $K_i$ occur in opposite pairs.

In the resulting unshifted list, each vector must occur evenly up to sign. Otherwise, in a direction containing an odd multiplicity take the largest absolute coefficient of odd multiplicity and examine the jump at its reciprocal. All larger multiples occur evenly. The $F(Px)$ terms cancel because $n$ is even. For each pair $\pm K$ the remaining vectors are $P\pm K$ and the multiples of $K$ in the table.

If some $K$ is not parallel to $P$, take a real linear functional vanishing on $P$ but nonzero at that $K$. Perturb slightly so that the largest absolute value on the pairs is positive and attained at a unique pair $\pm K_*$, while the value on $P$ stays smaller in absolute value. Then $DK_*$ has strictly largest absolute value among the remaining vectors, contradicting even multiplicity.

All forms are therefore parallel. Write $P=BV$ with $B>0$ integral, and choose the representatives $K=qV$ with $q>0$. For the largest $q=Q$ the largest coefficient must cancel, forcing $DQ=B+Q$. For $D=3,4$ the pair at $Q$ cancels entirely since $B-Q=(D-2)Q$. No smaller pair can remain, since its largest $q'$ would have $B+q'>Dq'$. For $D=6$, $B=5Q$ and the largest pair leaves $Q,2Q,3Q,4Q$. A smaller pair would again give an unmatched $B+q'>Dq'$ above $4Q$, and without smaller pairs the four coefficients cannot cancel either.

We conclude $D=3$ or 4, $n=2$, and $(D-1)K=\pm P$. The lattice property gives $u_i=1\pm1/(D-1)$ modulo $m$ eventually. The exact calculation at the start then forces the exact cutoff, contradicting the assumed counterexamples. This finishes necessity.

## Mixed levels at almost every cutoff

A proof using short relations could try to combine rows from different levels. Here is a limitation on that strategy as well. Write $B_{d,u,a}$ for the [four-floor row](pair_transport.md#1-the-equations) at $d=p,s,m$ on the common unit columns modulo $m$. At lower levels reduce $a$ modulo $d$, leaving the bits unchanged.

**Theorem.** Fix $N$. As $\min(p,s)\to\infty$, the fraction of $0\le a<ps$ for which there is *any* nonempty zero sum of at most $N$ distinct rows $(d,u)$, with $u$ a unit other than 1, tends to zero. This allows the rows to depend on the cutoff and the primes.

In particular, a proof by adding at most a fixed number of the original equations to get $0=1$ cannot handle every cutoff. A short argument that implicitly sums many rows remains possible. The theorem says nothing about the fraction of solvable systems.

![Seven examples with at most three terms from any level](pair_sparse.svg)

The [example calculation](audit_mixed_short.py) includes all cutoffs and omits the tautological multipliers at 1. It tests vanishing of the coefficients alone, independently of any target.

**Proof.** Suppose the fraction stays above some $\delta>0$ on a sequence of pairs. Consider the three coordinates

$$
 \rho_d(a)=(a\bmod d)/d,\qquad d=p,s,m .
$$

Each pair of coordinates for a uniform random $a$ tends in distribution to the uniform measure on the unit square. For $p,s$ this is the Chinese remainder theorem. For $p,m$, write $a=pj+i$ with $0\le i<p$ and $0\le j<s$. The coordinates are $i/p$ and $j/s+i/(ps)$, within $1/s$ of an independent grid. The same proof works for $s,m$.

Choose $a$ uniformly from the bad cutoffs instead. Along a subsequence the triples have a weak limit on the compact cube. Each two-coordinate marginal is dominated by $1/\delta$ times uniform measure, by testing nonnegative continuous functions before taking the limit. Consequently we can choose a point of its support such that **every two coordinates together with 1 are linearly independent over the rationals**. Indeed the excluded sets project onto a countable union of lines of area zero. Taking successively smaller neighborhoods of this point gives actual bad cutoffs along a further subsequence converging to this triple. Denote the limits by $\rho_d$, using $d$ as the level label.

Choose one witnessing relation at each such cutoff. Pass to a subsequence with its length and the level of each term fixed. Repeat the torus construction above, now with coordinates $j/d$ at each level and $u_i j/d_i$ for the selected rows. Each coordinate is an integer multiple of $j/m$, so the character calculation and saturation argument are unchanged. Denote the resulting forms by $P_d,L_i$ and put $K_i=L_i-P_{d_i}$. Every $K_i$ is nonzero and the $K_i$ at any one level are distinct, by eventual exact congruence. The limiting identity has summands

$$
 F(K_i x+\rho_{d_i})+F(L_i x)+F(P_{d_i}x).
$$

Take any shifted term and a primitive direction $V$ with $K_i=q_iV$. Its jump at $Vx=-\rho_{d_i}/q_i$ cannot meet a parallel unshifted jump because $\rho_{d_i}$ is irrational. A parallel shifted jump in a different level would force a rational linear relation between 1 and the two cutoffs. In the same level it would force $q_i=q_j$ by irrationality. Thus at a generic point on this hyperplane just one bit changes, contradicting the identity. This proves the density assertion.

The quantifier is over cutoffs for **each** sequence of prime pairs with both primes growing. No distributional assumption on the primes is used. We do not obtain a rate or a conclusion for fixed $p$.

## Scope of the check

The [direct audit](audit_pair_sparse.py) compares every pair of upper rows at every interior cutoff for the 72 pairs $3<p<s$ through product 600. Exactly the two stated coincidences occur after reflection. It checks both exceptional orientations at both coincidences. The third cutoff gives equal targets, so that particular coincidence does not reject either exceptional orientation.

The asymptotic classification above is a paper argument. The [Lean calculation](PairCollision.lean) covers the quarter identity and exceptional obstruction. The asymptotic theorem has no computational threshold in this proof.

~~~sh
python3 -B audit_pair_sparse.py
python3 -B audit_mixed_short.py
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, writing and checks. Draft for independent review.
