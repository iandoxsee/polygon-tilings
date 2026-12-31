# How one Lucas failure would constrain all the others

**Proof draft for independent review.** A fixed Lucas sequence is conjectured to have a new prime of odd exponent at every sufficiently large index. We cannot yet rule out a single failure. We can make one hypothetical failure constrain **all other sequences at that index**, with no bound on how many primes divide the index, how large they are, or how often they repeat.

Let $P,Q$ be coprime nonzero integers. Assume the roots of $X^2-PX+Q$ have nontorsion ratio. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Failure means no prime outside $P^2-4Q$ first divides this sequence at the given positive index to odd order. Use $n=N$ or $2N$ with **odd** $N>10201$. The numerical cutoff is for convenience.

**Proposed comparison theorem.** Suppose there is a failure at $n$ with $Q_1\equiv2\bmod4$. Write $s=1$ at $N$ and $s=-1$ at $2N$, $\eta_j=\zeta_N^j+\zeta_N^{-j}$ and
$$
 B_i(j)=P_i^2-2Q_i-sQ_i\eta_j,\qquad j\in G=(\mathbb Z/N)^\times/\{\pm1\}.
$$
Any second failure at $n$ must satisfy the corresponding conclusion.

* If $Q_2\equiv2\bmod4$, the sign patterns of $B_1,B_2$ agree up to a common sign. Since their negative sets are nested, distinct patterns would have to be the two constant extremes.
* Otherwise the signs of $B_2$ must agree up to a common sign with those of the reference $R_2$ below. This is the [matched interval](matched.md) condition.

These statements allow **varying coefficients**. In particular two fixed nonreal sequences, distinct after normalizing $P$ to $|P|$, with at least one $Q_i\equiv2\bmod4$, cannot both fail at any sufficiently large $n$ with $4\nmid n$. No unit-signature or class-number assumption is needed. Previously our [two-sequence comparison](first-jumps.md) for two twice-odd second coefficients forced a large signature deficiency.

Indeed for nonreal roots the angle $x_i=\arccos(|P_i|/(2\sqrt{Q_i}))/\pi$ is irrational. At odd $n$ the negative set is the prefix $\|j/N\|<x_i$, and at twice odd $n$ it is a suffix with threshold $1/2-x_i$. For two fixed distinct normalized pairs the angles differ because $P_i^2/Q_i$ is in lowest terms. In the second bullet the reference has only rational boundaries or none. The folded units meet every fixed open subinterval eventually by inclusion-exclusion, since the counting error $O(2^{\omega(N)})$ is $o(\varphi(N))$. This proves the fixed-pair consequence.

![Four boundary changes on a nine-point grid](common-failure.svg)

## 1. Pair the hypothetical failures at two

In $K=\mathbb Q(\zeta_N)^+$ write $B_i=B_i(1)$. The choice $-\zeta_N$ gives a primitive $2N$th root. When $Q_2\not\equiv2\bmod4$, choose $\epsilon=\pm1$ congruent to $-Q_2\bmod4$ for odd $Q_2$ and take
$$
 R_2=\begin{cases}
 1 & 4\mid Q_2,\\
 \epsilon(2+s\eta_1)& 2\mid P_2,\\
 -1+\epsilon s\eta_1& P_2 Q_2\text{ odd}.
 \end{cases}
$$
Define $A=B_1$ and take $C=B_2/B_1$ in the first bullet, $C=B_2/R_2$ in the second. At the places above two
$$
               A\equiv1+2\eta_1,\qquad C\equiv1\pmod4 .
$$
The reference is a dyadic unit because the reduced root of unity has odd order $N>3$. Let $F,V$ be the binary signs of $A,C$ in embedding order, negative recorded as one. Up to a constant, $V$ on folded units indicates **one interval**. Indeed it is a sum of at most two prefixes up to constants. This includes real roots with constant signs.

At odd places a possible odd valuation of any of these factors can occur only over the largest prime $q$ of $N$. The [order argument](class-growth.md#1-from-failure-to-unramified-classes) applies to $B_i$ regardless of parity. Outside the index a prime dividing the norm has exact order $n$ for the reduced root ratio, hence gives first occurrence outside the discriminant. Its trace is prescribed in the prime field, so only one degree-one prime can divide the factor. Its valuation must be even by failure. At an odd index prime $\ell$ the reduced order $n/\ell^{v_\ell(n)}$ divides $\ell\pm1$, forcing $\ell=q$ if this can occur. For the references the reduced order divides 2 or 6, which gives the same restriction here.

Use $J=G$ if there are no odd valuations. Otherwise write $N=Mq^e$, $(q,M)=1$, $M\le q+1$, and take $J$ the inertia group at $q$, the image of the local units at $q^e$. For $h\in J$ the quotients $h(A)/A,h(C)/C$ have even valuations at all odd places, since inertia fixes the primes over $q$. The two sequences need not select the same prime of $K$.

Regard vectors as elements of $\mathbb F_2[G]$ with star denoting inversion. The coefficient at $j$ in $FF^*$ is a correlation. By quadratic Hilbert reciprocity, pairing the first quotient with all its conjugates and pairing the two quotients with all relative translations gives
$$
       (1+h)^2(FF^*+R)=0,\qquad (1+h)^2 VF^*=0,\qquad
       R(j)=\operatorname{Tr}_{K/\mathbb Q}(\eta_1\eta_j)\pmod2 .        \tag{1}
$$
Indeed the real bit is the dot product of the signs. The odd finite symbols are trivial. At two, unramified here, the [local bit](one-unit.md#2-the-forced-zero) of $1+2a,1+2b$ is the residue trace of $ab$. Summing over places gives the trace displayed, differenced in both slots, or zero when one slot comes from $C$. Both correlations carry $(1+h)(1+h^{-1})$, which becomes $(1+h)^2$ upon multiplying by $h$.

## 2. The trace selects all repeated primes at once

Write $c_N(u)=\sum_{a\in(\mathbb Z/N)^\times}\zeta_N^{au}$. Then $R(j)=c_N(1-j)+c_N(1+j)$ modulo two by unfolding conjugate pairs. In the full unit group let $H_p$ be the local kernel of reduction from $p^a\parallel N$ to $p^{a-1}$, acting trivially elsewhere. This is the whole local unit group when $a=1$. Write $S_p=\sum_{h\in H_p}h$. By the prime-power geometric sum
$$
 c_N(1-j)\equiv\prod_{p^a\parallel N}
 \big([j=1\bmod p^{a-1}]+[j=1\bmod p^a]\big)\pmod2.
$$
Thus $R$ is the image of $\prod_p(1+S_p)$ after folding. Since $S_p^2=|H_p|S_p$, in the folded group ring we have
$$
              R^2=E=\prod_{p^2\mid N}(1+S_p),\qquad E^2=E .
$$
Multiplying the first identity in (1) by $RV$ and the second by $RF$ and adding cancels the unknown sign $F$ completely. We obtain
$$
                         (1+h^2)EV=0\quad(h\in J).                 \tag{2}
$$
There is no division by a group-ring element. In particular zero divisors are harmless.

## 3. A grid cannot hide four changes

From now on take the interval representative of $V$. Complementing a word preserves (2) since projections send constants to constants. The nine-point drawing illustrates the derivative only. The grid sizes in the proof are squarefree.

Put $d=\prod_{p^2\mid N}p$. For any unit $j$ every entry of
$$
                  j+kN/d\pmod N,\qquad k\bmod d
$$
is a unit, since $\operatorname{rad}N\mid N/d$. On this grid $S_p$ sums all translations of $k$ by the subgroup of order $p$. Indeed the kernel multiplies by $1+bN/p$ and the starting position is a unit modulo $p$. Thus $E$ on each grid is the same sum of at most $d$ translations, independent of $j$.

Assume $d>1$. If $EV=0$ on a grid then $V$ is constant on that grid. To see this, evaluate its polynomial $\sum_k V(j+kN/d)Z^k$ at a primitive $d$th root $Z$ in characteristic two and also at $Z^{-1}$. Each $S_p$ disappears by the geometric sum. Both evaluations of the original grid must therefore vanish. The same holds for its cyclic first difference. But that difference has at most four ones, since we traverse a folded interval once around the circle. Their number is even. Two distinct powers cannot add to zero. If four distinct powers add to zero and their inverses also add to zero, their first and third elementary symmetric functions vanish. Their monic quartic has zero derivative, impossible for distinct roots.

If all grids are constant then the entire folded interval word is constant. A grid filled with ones contains a folded position at most $1/(2d)$ and one at least $1/2-1/(2d)$ in normalized units. Every grid meets the interval between those two bounds, of length $1/2-1/d$. For $d\ge5$ this length exceeds $1/d$. For $d=3$ write the folded positions $u,1/3-u,1/3+u$ with $0\le u\le1/6$ and use the middle one. Every grid therefore has a one and hence consists of ones. If no grid was filled with ones, all entries were zero.


## 4. Inertia squares suffice

If $d>1$ and either $J=G$ or $q^2\mid N$, then $J^2$ contains a subgroup $H_p$ of odd order $p$ used in $E$. By (2), $EV$ is invariant under this subgroup. Applying $1+S_p$ therefore gives zero, yet $(1+S_p)E=E$. Section 3 finishes this case.

Otherwise $q$ occurs once. Write $N=Mq$. In the case $J=G$ still to consider, $d=1$ and we may restrict to inertia at $q$ without assuming a bound on $M$. In all cases now
$$
                            q-1>8d.
$$
Indeed if $J$ was restricted, $M\le q+1$, $d^2\mid M$, and $N>10201$ forces $q\ge101$. If $d=1$ and $N$ is squarefree then already $q\ge11$.

Take a unit residue $a\bmod M$ and walk through $a+tM$ for $t\bmod q$, omitting the single multiple of $q$. By (2) the value of $EV$ depends at most on the quadratic character modulo $q$ along this progression. If the two values differ, exactly $(q-1)/2$ adjacent pairs avoiding the omitted point change value, since
$$
                 \sum_{x\bmod q}\left(\frac{x(x+M)}q\right)=-1 .
$$
The sum follows by completing the square and counting the $q-1$ factorizations of a fixed nonzero difference of squares. Yet $EV$ is a sum of at most $d$ translates of the interval word. Each changes at most four times around the progression, even if we temporarily use the interval definition at the omitted point. This contradicts $q-1>8d$. Thus $EV$ depends only on the residue modulo $M$ among units.

When $d=1$ this makes $V$ constant on each such progression. A progression filled with ones forces the defining interval to include $[2/q,1/2-2/q]$ because only one grid point was omitted. Each of the interval and its negative has length greater than $1/q$, so one omitted point cannot eliminate both. So $V$ is constant.

When $d>1$, compare the shifts $N/d$ and $bM$ for $b$ nearest to $q/d$. Their normalized difference is at most $1/(2q)$. In each progression choose $j$ such that $j,j+bM$ are units and
$$
                EV(j+N/d)=EV(j+bM).
$$
Indeed exclude the two possible nonunits and, for each of the at most $4d$ translated boundaries, at most one point of the progression where the two shifts could straddle that boundary. The grid spacing is $1/q$. This leaves a choice. The right side is $EV(j)$, so the values on residues $a$ and $a+N/d$ modulo $M$ coincide. This holds for every $a$, making $EV$ constant along each length-$d$ grid. As in the first paragraph this forces $EV=0$. Section 3 now gives the conclusion.

## 5. Consequences for a single sequence

Fix **one** nonreal recurrence with $Q\equiv2\bmod4$. If both $n$ and $rn$ fail, $r>1$ supported on primes of $n$, then
$$
              \|2r x\|\le 2/N,\qquad x=\arccos(|P|/(2\sqrt Q))/\pi .
$$
Indeed [sampling](index-reduction.md#what-changes-under-sampling) gives a failure at $n$ for coefficients $(V_r,Q^r)$ where $V_r$ is the sum of the $r$th powers of the characteristic roots. Here $4\mid Q^r$, so its reference is one. The comparison forces the sampled prefix to be empty or full. Its angle is $\|rx\|$ and the folded units include $1/N$ and $(N-1)/(2N)$, proving the estimate at either parity.

The [linear form in logarithms bound](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) gives $\|2r x\|\gg_{P,Q} r^{-C}$ for a fixed $C>0$. Thus $r\gg_{P,Q} n^{1/C}$. Consecutive failures on any such divisibility chain starting at odd or twice odd indices must have a **power gap**. This leaves open isolated failures and chains with rapidly growing ratios. This proof requires an initial index not divisible by four.

## 6. A single list across the two parities

In fact take the two indices independently from $N,2N$. Use the appropriate $s_i$ in each factor and reference. The residue at two does not see this change of sign. Inertia at $q$ still works for both and the proof gives the same constant-sign conclusion for the ratio in §1. Across parities a prefix and suffix agree up to sign precisely when their cutoffs give the same cell, apart from the constant patterns.

For **any finite list of distinct normalized nonreal sequences with $Q_i\equiv2\bmod4$**, for all sufficiently large odd $N$ at most one of the $2k$ terms can fail, counting both indices $N$ and $2N$ for each of the $k$ sequences. Indeed equality of opposite-parity limiting cutoffs would give
$$
                P_i^2/Q_i+P_j^2/Q_j=4 .
$$
The denominators must agree by coprimality, but the two odd squares then sum to a multiple of four. This is impossible even if $i=j$. The fixed-pair statement above also excludes any simultaneous failure with another fixed nonreal sequence having $Q_j\not\equiv2\bmod4$ at either parity. There is no such restriction here on two failures both in those other coefficient classes.

For a single fixed sequence in the twice-odd class this gives a direct witness result. At **every sufficiently large odd $N$**, at least one of $U_N$ and $U_{2N}$ has a witness at its own index. The same reasoning excludes simultaneous failures at $N$ and $2^aN$ for any fixed $a>1$ by sampling at stride $2^{a-1}$ on level $2N$. This conclusion still allows one failure per pair.

## 7. Even a growing list works

There is a quantitative version with no sequence-dependent threshold. Put
$$
               L_N=2^{\omega(N)+1}/\varphi(N).
$$
Every open interval inside $(0,1/2)$ of length greater than $L_N$ contains a folded unit divided by $N$. Inclusion-exclusion counts the units with error at most $2^{\omega(N)+1}$. For a cutoff $z$ use $f(z)=2+2\cos(2\pi z)$, with derivative bounded in magnitude by $4\pi$. The cutoff values under $f$ are $P_i^2/Q_i$ or $4-P_i^2/Q_i$. Distances to the endpoints or to rational references are at least $1/Q_i$, since $f(0),f(1/2),f(1/3),f(1/6)$ are integers and the cutoff is irrational.

* If $4\pi L_N B^2<1$, take **all** admissible normalized nonreal pairs with $Q\equiv2\bmod4$ and $Q\le B$. Distinct cutoffs at either parity have $f$-values separated by at least $1/B^2$ by §6 and rational spacing. No two are in the same cell, and none is extreme. At most one failure is possible in the entire list at $N,2N$ combined.
* Comparing the two parities of a **single** pair, the nonzero difference has denominator dividing $Q$, so $4\pi L_N Q<1$ suffices. The same linear budget $4\pi L_N Q_2<1$ excludes any simultaneous nonreal failure with $Q_2\not\equiv2\bmod4$ if a twice-odd failure exists, regardless of the size of that first pair.

Since $L_N=N^{-1+o(1)}$, these budgets include $B=N^{1/2-\varepsilon}$ and $Q=N^{1-\varepsilon}$ respectively for any fixed $0<\varepsilon<1/2$ and all sufficiently large odd $N$. These are counts **across coefficients at a given odd part**, not finiteness for a fixed sequence over varying indices.

**Verification.** [DyadicComparison.lean](DyadicComparison.lean) checks the ring cancellation and the four-term obstruction ([axioms](dyadic-comparison-lean.txt)). The [diagnostics](audit_common_failure.py) test the trace, projection and interval argument. The arithmetic and the full theorem remain paper proofs. Ian Doxsee used Astra 6.3 extensively.

