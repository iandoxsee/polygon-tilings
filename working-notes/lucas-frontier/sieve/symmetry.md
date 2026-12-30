# A missing prime forces many different sign patterns

**Proof draft for independent review.** Use the [return hypotheses](period-switch.md). Thus $P,Q$ are nonzero coprime integers, $P^2<4Q$, and the characteristic roots have nontorsion ratio. Let $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. An odd prime $q$ outside $Q(P^2-4Q)$ first divides at $H=2^c h$, with $h\ge5$ odd. Set $a=\operatorname{rad}(h)$ and let $A_i$ be the product of its $i$ largest prime factors, using all of them if fewer are available. A witness is a first prime divisor of odd valuation outside the discriminant.

Let $d=(q-1)/2$, $G=\mathbb F_q^\times/\{\pm1\}$, and $\delta$ be the codimension of the [sine signatures](period-switch.md) on $G$. All large-prime thresholds below are independent of the coefficients, $H$ and the exponent $b\ge1$.

**Theorem draft.** For each fixed $0<\epsilon<1/3$ and sufficiently large $q$, failure at any $Hq^b$ has the following consequences.

1. If $A_3\le q^{1/3-\epsilon}$ the projected word has **all $d$ distinct dilates**. In particular $d$ divides the order of the action of a generator on the orthogonal complement of the signatures, and $2^\delta\ge d+1$.
2. Without any condition on $a$, either the same full orbit occurs or $\delta>q^{1/63-\epsilon}$. In particular **$\delta\ge\log_2((q+1)/2)$** for all sufficiently large $q$. Compare the [progression bound](agreement.md) of half a logarithm with a lower order loss. The full orbit also gives $\delta\ge\operatorname{ord}_r(2)$ for each odd prime $r\mid d$, by the order formula for the general linear group.
3. Suppose $-1$ is a power of two modulo the odd part of $q-1$, allowing modulus one. Then **there is a witness at every $Hq^b$** if $q\equiv3\bmod4$ or $A_3\le q^{1/2-\epsilon}$. This criterion does not involve $\delta$. The first branch needs no lower threshold. In the second branch failure also requires $\delta>q^{1/42-\epsilon}$ even without a restriction on $A_3$.

This last criterion extends the [return rotation method](return-turn.md) to all coefficient parities, with the indicated size test when $q\equiv1\bmod4$. For $Q\equiv2\bmod4$ keep the stronger [existing results](full-quarter.md) where applicable. For example, if each prime of $a$ is at most $q^{1/7}$ then $A_3\le q^{3/7}$, even when $a$ itself is close to $q/8$. The hypothesis on powers of two remains substantial. The method does not handle an arbitrary index at which no old prime occurs in the cyclotomic factor.

![A mixed difference vanishes on one interval, forcing a first difference to vanish on all long intervals.](symmetry.svg)

## 1. The two directions

At failure, by [the projection](period-switch.md#2-the-projected-word), $q\equiv\pm1\bmod a$ and the following nonconstant binary function satisfies $Y+\mathbf1\in\mathcal S_q^\perp$ on $G$.
$$
 u(x)=[(x,a)=1],\qquad
 B_k(x)=\sum_{|x+vq|\le k}u(x+vq),\qquad Y=B_k+B_l.
$$
Here $k$ is the moving cutoff and $l=0,\lfloor hq/6\rfloor$ or $\lfloor hq/3\rfloor$. Extend by the formula at zero. Each list of $v$ is consecutive and changes only at the two ends modulo $q$. On any interval of fixed lists, taking one step in $x$ shifts the coprimality tests along each list by one, possibly backwards. Thus $D(x)=Y(x)+Y(x+1)$ is a sum of at most **four** translates of $u$ where both positions use the same lists.

Suppose $Y(jx)=Y(x)$ for a unit $j$ modulo $q$. Put $s=j^{-1}\bmod q$ and $z=jx$. The mixed difference in steps $1,s$ gives
$$
 D(x)+D(x+s)=D(z)+D(z+j). \tag{1}
$$
Indeed rotating the four arguments gives $z,z+j,z+1,z+1+j$. Each side uses at most eight translates on intervals of fixed lists avoiding the changes. The gain comes from applying (1) on just **one** long interval and then summing in $x$.

Write $\lambda$ for the shortest Euclidean length of a nonzero integer vector $(x,z)$ with $z\equiv jx\bmod q$. We prove the key assertion
$$
                 \lambda\ge A_3 q^\epsilon
       \quad\Longrightarrow\quad \text{no such symmetry for sufficiently large }q. \tag{2}
$$

## 2. How many primes does it take to change a bit?

Let $F$ be an XOR of at most eight translates of $u$ as a function on $\mathbb Z/a$. A default choice fixes the residues at primes $\le8$ and avoids all forbidden residues at every larger prime. This is possible since there are at most eight translates. If $F$ is nonconstant we can attain both values by varying the small residues and specifying at most **three** larger primes, avoiding forbidden residues at all the others.

To prove this, fix the small residues first and delete the terms they kill. Each larger prime can delete one class of terms, grouped by their shift modulo that prime, or none. If variation at these primes changes the parity, some nonempty intersection of deletion classes, taken at distinct primes, has odd size by inclusion-exclusion. Use a minimal such set of $r$ primes. Sort the terms into $2^r$ boxes by membership in the chosen classes. Every box except possibly the box of no memberships has odd size. Indeed its parity is the sum of the parities of intersections obtained by imposing any subset of its missing memberships. Only the full intersection contributes. Hence $2^r-1\le8$, or $r\le3$. Deleting just those $r$ classes changes parity by the same calculation. If variation comes only from the small residues, no large prime needs specifying. With four terms the corresponding bound is two.

## 3. Realizing the two choices together

Consider intervals $I,J$ of ordinary representatives modulo $q$ with $|I|\gg q$ and $|J|\gg q^{1-\epsilon/2}$. We claim that a prescribed choice of the preceding type on one side, and a default choice on the other, can be realized simultaneously by $x\in I$, $z\in J$, $z=jx\bmod q$. Each side may use different shifts. We include any small primes of $a$ in the fixed residues on both sides, so the product of the two fixed moduli is $O(A_3)$.

For any given residues on $x,z$ modulo $d_1,d_2\mid a$ the number of such pairs is
$$
 \frac{|I||J|}{q d_1d_2}+O(1+q/\lambda).
$$
Indeed the points form a lattice coset of determinant $qd_1d_2$ by the Chinese remainder theorem. Its shortest length $L$ is at least $\lambda$. To see the error, slice a rectangle of unit boxes about the integer positions along a shortest primitive lattice vector. The parallel lines have spacing $qd_1d_2/L\gg L$ by the planar lattice bound (or reduce the second basis vector along the first). Counting along them costs $O(1+q/L)$ in rounding. Their section lengths have total variation $O(q)$ by convexity, giving $O(q/L)$ more for replacing their sum by the integral divided by the spacing and by $L$.

Expand the remaining avoidances by inclusion-exclusion. At each free prime there are at most eight distinct forbidden residues per coordinate, so at most $9^{2\omega(a)}=q^{o(1)}$ terms in all since $a\le q+1$. Each free prime contributes a main-term factor at least $1-8/p$ for each coordinate where it is free. The combined loss is at worst $q^{o(1)}$ since $p>8$. Thus the main term is at least $q^{1-\epsilon/2-o(1)}/A_3$ and the error is $O((1+q/\lambda)q^{o(1)})$. Under (2) the count is positive.

## 4. One interval suffices

Choose intervals $I,J$ each of length $\gg q$ on which the respective formulas on the left and right of (1) are fixed, keeping reductions modulo $q$ fixed as well. There are only a bounded number of changes. If the left word on $\mathbb Z/a$ were nonconstant, both values could occur against the same default value on the right, by §§2–3. Therefore the left word is constant. Every translate of $u$ has even sum on the odd period $a$ since $\varphi(a)$ is even. The constant is zero.

It follows that $Y(x)+Y(x+s)$ is constant for $x\in I$, since successive values agree. **By symmetry this is $D(z)$.** Now keep $I$ and take any interval $J$ of length $\gg q^{1-\epsilon/2}$ on which $D$ has a fixed formula. Both values of a nonconstant word there could occur with $x\in I$, by the same counting argument with no restrictions on $x$. Thus the word for $D$ is identically zero there, again by parity. On every fixed-list interval for $Y$ of length at least $q^{1-\epsilon/2}$ this makes the entire word for $Y$ constant on $\mathbb Z/a$ by invariance under adding one. Its sum is even, so this constant too is zero.

## 5. Short intervals cannot carry the support

On $1,\ldots,(q-1)/2$ the moving list changes at most once. The reference has at most one interior change, within one of $q/6$ or $q/3$ when present, since the fractional part of $h/6$ or $h/3$ is a multiple of $1/6$. A cutoff at an integer or half-integer multiple of $q$ before flooring gives no interior change. Thus at most one nonempty interval can be shorter than $q^{1-\epsilon/2}$ for large $q$. A short interval of length $R$ is adjacent to an endpoint or to the reference change. Simultaneous changes leave no short intermediate interval. Across a boundary shared with a long interval exactly one entry is added or removed. Its long neighbor has zero word, so on the short interval $Y$ is a single translate of $u$.

There must be a hit since $Y$ is nonconstant on $G$. All hits lie in that interval and its negative. If $x$ is a hit then so is $z=jx$. Reducing $6x,6z$ to least absolute residues gives a nonzero lattice vector of length $O(R+1)$ by the locations above. Hence $R\gg\lambda\ge q^\epsilon$. Inclusion-exclusion gives at least
$$ R\varphi(a)/a-O(2^{\omega(a)})\gg Rq^{-o(1)} $$
hits in the positive interval. But the lattice estimate of §3 in two rectangles of side $R$ gives only $O(1+R/\lambda+R^2/q)$ pairs (use the same slicing proof with diameter $O(R)$). Since $R<q^{1-\epsilon/2}$ this is impossible. This proves (2).

## 6. The orbit and the power bounds

If there are fewer than $d$ dilates, the stabilizer in $\mathbb F_q^\times$ strictly contains $\{\pm1\}$. Some member has $\lambda\ge(q/2)^{1/3}$. Otherwise choose a shortest vector for each member and represent it by the rational number $z/x$ reduced from that vector. These representatives respect multiplication over the rationals since the two cross products testing a product relation have difference divisible by $q$ and of magnitude less than $q$. The resulting finite subgroup of $\mathbb Q^\times$ is contained in $\{\pm1\}$, a contradiction.

Use (2) with $\epsilon/2$ to prove part 1. All translates of the nonzero $Y+\mathbf1$ lie in the invariant orthogonal complement, so a full orbit requires $2^\delta-1\ge d$. If $a$ is prime, [the interval rank bound](rank-cover.md) gives $\delta+1\gg\sqrt q$ since $Y$ is a constant plus at most four intervals of possibly different steps by inclusion-exclusion. Otherwise every prime of $a$ is at most $2500(3\delta+2)^7$ by [splitting the period](split-period.md). Thus $A_3\ll(\delta+1)^{21}$. This proves part 2 by part 1, taking a sufficiently small positive loss in the exponent. When $\epsilon\ge1/63$ use a smaller loss first.

## 7. A symmetry without measuring signatures

Here is the adaptation of the [earlier self-pairing](quarter-turn.md) needed for all coefficient parities. At failure take the [normalized element](period-switch.md#2-the-projected-word) at conductor $hq$, and norm it to the real field of conductor $q$, obtaining $W$. The sign bits are $Y$ since constant shifts disappear on the even fibers. We have $W\equiv1\bmod4$ locally at two. In the exceptional normalization $2\Vert Q$, $2^{\max(c-1,0)}q^{b-1}=1$, squarefree $h$ is already excluded by the [squarefree theorem](squarefree-complete.md). Otherwise use the norm of $Z_0$ directly in that case, since the reference has norm one modulo four by [the repeated-prime trace](period-switch.md#2-the-projected-word). All odd finite valuations are even except at the unique place over $q$, where the valuation is one by the rational norm.

Pair $W$ with each conjugate $\sigma_g W$ by Hilbert reciprocity. Odd places away from $q$ give trivial symbols by parity. At two a unit congruent to one modulo four defines a split or unramified extension, giving trivial pairing with units. The ratio $\sigma_g W/W$ has residue $g^2$ at $q$ by taking the uniformizer $2-\zeta_q-\zeta_q^{-1}$. Thus the symbol there is $(-1/q)$. In the binary group ring this says
$$ YY^*=(d\bmod2)\sum_{g\in G}g $$
where the star inverts group elements. Summing coefficients gives $|Y|\equiv d\bmod2$. Hence $F=Y+\mathbf1$ satisfies $FF^*=0$.

Choose a generator and write $d=2^e m$ with $m$ odd. Modulo $X^d-1=(X^m-1)^{2^e}$, inversion sends each root to a Frobenius conjugate by the hypothesis on two. Thus $F$ and its reciprocal have equal vanishing multiplicity there, and $F$ vanishes to order at least $\lceil2^e/2\rceil$ at every root. For $e=0$ this forces $F=0$, impossible. Otherwise $(1+X^{d/2})F=0$. This is invariance of $Y$ under a square root $j$ of $-1$ modulo $q$. Now $q\mid x^2+z^2$ on the graph, so $\lambda\ge\sqrt q$. Apply (2) and the bound on $A_3$ in §6. This proves part 3.

[Finite checks](audit_symmetry.py) test the mixed difference, the pattern argument and the group calculation. The estimates are asymptotic paper arguments. No end-to-end formal verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.

[MixedSymmetry.lean](MixedSymmetry.lean) verifies the mixed identity, the telescoping step, endpoint cancellation and the odd-period parity implication. The matching hypothesis in **matched_interval** needs the lattice argument on paper. Reproduce the [axiom output](mixed-symmetry-lean.txt) with Lean 4.24.0 using `lean -DwarningAsError=true MixedSymmetry.lean`.
