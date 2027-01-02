# Arithmetic and paired local tests at 679 and 903

[Uniform class criterion](ray-criterion.md) · [Uniform collision lemma](geometry25.md) · [Arithmetic at 679](audit25-679.md) · [Arithmetic at 903](arithmetic-903.md) · [Census](index-census.md)

**Computer-assisted proof draft.** With the [usual admissibility and witness definitions](index-census.md), the proposed conclusion is a witness for every index
$$
 2^a7^b97^c \quad\text{or}\quad 2^a3^b7^c43^d,
 \qquad a\ge0,\quad b,c,d\ge1.
$$
Both cases fail the full projected digit test for **every** odd subgroup, as checked [earlier](inertia-stops.txt). We use a common proof. A weaker arithmetic assertion on two representatives after imposing the real and local geometry suffices for the division step. The proof combines [unknown valuation and sign tests](orbit-ambiguity.md), [odd-action descent](inertia-reduction.md), and [the local half equations](closed-orbit.md). Those upstream results and the new number-field and geometric arguments remain on paper.

## 1. Starting classes

For $N=679,903$ write $K=\mathbb Q(\zeta_N)^+$, $G=(\mathbb Z/N)^\times/\{\pm1\}$, $D=|G|$, $q$ the largest prime of $N$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$. Use the following multipliers modulo sign.

| $N$ | $D$ | $H$ | $k$ | $J=\langle H,k\rangle$ | $[K^H:\mathbb Q]$ |
|---:|---:|---|---:|---:|---:|
|679|288|$\langle326\rangle$|62|9 elements|96|
|903|252|$\langle209\rangle$|130|9 elements|84|

Both $H$ have order three, and $k^3=1$ in $G$. For $A=H,J$ let $e_A=1+\sum_{j\in A}j$ on binary modules. Assume a failure at $N$ or $2N$ and take $s=1,-1$ respectively. Put
$$
 z=s(P^2/Q-2),\qquad B_i=sQ(z-\eta_i).
$$
The [valuation argument](inertia-reduction.md#1-arithmetic-setup) gives even valuations away from $q$ and dyadic units. For $Q\equiv 2\bmod4$ use $B_1$ directly. Otherwise set $U_i=B_i/\lambda_i$ where $\lambda_i=1$ for even $PQ$ and $\lambda_i=1+c'\eta_i$ for odd $PQ$, $c'=\pm1$ congruent to $sQ$ modulo four. The ideals of the $\lambda_i$ are invariant, so the projected valuation parities over the other primes vanish.

For each global unit $u$ test
$$
 s(x)\cdot s(u)+v_q(x)\cdot r_q(u)
          =\operatorname{Tr}_{(\mathcal O_K/2)/\mathbb F_2}(L(x)L(u)),
$$
where $s(x)$ denotes the signature vector, $v_q$ the valuation parities, $r_q$ the quadratic residue bits across places over $q$ and $L$ the dyadic digit. This is [quadratic reciprocity with valuations](orbit-ambiguity.md#2-reciprocity-with-extra-variables). We use the sine units at **all divisors** $f>1$ of $N$, with every positive odd multiplier below $f$ prime to $f$. Write $\xi=\zeta_N^{N/f}$. Then the unit is $\sum_{j=-(a-1)/2}^{(a-1)/2}\xi^j$. Its signs at embedding $i$ are $\lfloor ai/f\rfloor-\lfloor i/f\rfloor$ modulo two. For the digit use the sum of $1/(1+\xi)$ and $1/(1+\xi^a)$ modulo two. To evaluate $r_q$ use the same Laurent polynomial at the reduced roots. Since $q\equiv\pm1\bmod N/q$ the real residues lie in $\mathbb F_q$. If $\xi$ reduces to one, use $a$.

* With $x=e_J[B_1]$ in the $Q\equiv2$ row, the digit is $e_J\eta_1^2$. No projected prefix of the ordered real embeddings and no projected valuation vector over $q$ satisfy reciprocity simultaneously. This includes complements because $e_J$ kills constant bits.
* In the other rows take $x=e_J[U_1]$. Its digit is zero by the [mod-four calculation](composite-orbit.md#4-extension-of-the-all-height-test). The possible signatures are projected prefixes XOR the projected signature of $\lambda_1$. The only passing signature and valuation pair is zero. The programs test 289 and 253 cuts respectively, allowing four and sixteen projected valuation patterns.

Thus $x$ is positive at all places and unramified everywhere finite, including two. At 903 the [ordinary class calculation](arithmetic-903.md) proves $e_J X(K)=0$ with $X(K)$ as in the [ray criterion](ray-criterion.md), so $x=0$.

**The surviving component at 679.** Here the same assertion about $J$ is false. Instead $e_H x=e_H[U_1]=0$ by [projected detection at 679](audit25-679.md). The $U_i$ therefore have constant square class within each $H$-coset. For $\ell=6791,14939,19013$ the [auxiliary screens](inertia-reduction.md#supplying-the-auxiliary-splitting) imply that every $U_i$ is a unit there and their characters agree across all cosets. This is checked for every projective residue, allowing zero at individual labels in the initial consistency tests. Hence $x$ is split above all three primes.

Apply [odd descent](ray-criterion.md#1-the-exact-reduction) to the space of $J$-moving classes in $X(K)$ split above these primes. Splitting descends because the primes split completely in $K$. A nonzero class would give a nonzero moving class in the odd field of degree nine, positive everywhere and unramified outside 7 and 97. The residue argument at 97 in [the arithmetic check](audit25-679.md) applies identically for $J$ since $J$ acts transitively on the three primes there. At 7 there is one prime. All valuation parities vanish. The four cubic norms now detect the class. The prime-conductor cubics and the second mixed cubic have trivial moving obstruction. In the first mixed cubic the three auxiliary primes detect all six moving $S$-unit dimensions, so its norm is trivial as well. Each norm is on the moving part since $J$ maps onto the full odd group. This contradiction proves $x=0$.

In both cases $e_J[U_1]=0$ means $[U_1]$ is invariant under $J$. This proves the starting comparison for $I=H\cup kH$. The argument requiring extra splitting at 679 occurs only here.

## 2. Global division and local obstruction

Use [the usual centers](orbit-descent.md#2-retain-just-the-necessary-square-classes). At $4\mid Q$ use $t=1/z$, $a_i=\eta_i$. Otherwise $t=z-c$, $a_i=1/(\eta_i-c)$ for the even center $c=\pm2$ agreeing with $z$ modulo eight, or $c=-c'$ for odd coefficients. The factors $1-ta_i$ have square ratios by the comparison and the sine quotient identities at the even centers. Their product descends as a square to $M=K^H$ by odd degree. Thus the genus-two curve $y^2=\prod_{i\in I}(x-a_i)$ has a point over $M$ at $x=1/t$.

For the Kummer representatives of a global class use the $e_H$ projection and the two orbits as in [the paired criterion](orbit-ambiguity.md#4-global-halves-from-the-paired-test). The sum of each representative over $H$ vanishes. At the index primes, the [collision lemma](geometry25.md) gives the following sharper restrictions.

* At 679 the primes above 7 are fixed by $H$. Above 97 the labels reduce in pairs since $62\equiv-1\bmod7$. Each pair has the same local square class. The two representatives share one projected valuation vector of dimension two.
* At 903 the primes above 7 and 43 are fixed by $H$. The six labels are distinct modulo 301 up to sign, so the projected valuations over 3 vanish too. There are no unknown valuation bits.

Write $R(s,v)$ for the left-hand vector of reciprocity tests and $D(l)$ for the right-hand vector evaluated at a digit $l$. The computed linear map on projected variables is
$$
 (s_1,s_k,v)\longmapsto
 (R(s_1,v),R(s_k,v),P(s_1,s_k)),
$$
where $P$ is the adjacent-pair mismatch across real embeddings. The shared $v$ is omitted for 903. The map is injective at every center. If a global class has zero projected Kummer digits, both projected signs and all projected valuation parities vanish. The $H$-moving ordinary obstruction is zero at **both** conductors by the earlier arithmetic. Thus all Kummer ratios are squares, giving a global half by [the pairing and odd norm argument](orbit-descent.md#3-from-local-divisibility-at-two-to-a-global-half).

For general digits take $(D(l_1),D(l_k),0)$ modulo the displayed image. This map vanishes on all global classes. Apply the [closed local test §4](closed-orbit.md) using this map for the obstruction. The two checks below use different coordinate systems for the same quotient.

| $N$ | Sign rank on one representative | Full paired rank | Rank after imposing $P=0$ first | Torsion rank | Rank including branch masks, modulo the paired image |
|---:|---:|---:|---:|---:|---:|
|679|190/192|386/386|194/194|0|5|
|903|164/168|336/336|168/168|8|9|

These ranks hold at all five centers. To see the smaller dimension, work in each real embedding of $M$. There are three bits for the three adjacent pairs. The two orbit parities agree since the total weight is even. The common all-ones vector has odd parity in each orbit. Removing this bit leaves two independent bits per embedding. Add the two shared valuation bits at 679. This is how the second calculation builds the constrained columns.

With $r,b$ the dyadic place counts in $K,M$, the required ranks are $2(r-b)$ and $2r-b-1$ respectively. Here $(r,b)=(6,6),(6,2)$, so the ranks force synchronization and agreement with the formal halves down to depth one. At 679 every deep obstruction is nonzero modulo torsion. The shallow test at infinity has no Artin–Schreier solution, and the two shallow odd-center obstructions are nonzero even after all masks. At 903 the final local trace equations fail in every required case. Shallow even centers cannot occur. Thus the [all-depth argument](closed-orbit.md#4-applying-the-result-to-lucas-failures) excludes a failure at $N$ or $2N$. [Sampling on the same support](PowerDescent.lean) gives the displayed families.

## 3. Verification and limits

[Polynomial implementation](paired-core.py) · [Log](paired-core.txt) · [CRT trace implementation](audit-paired-core.py) · [Log](audit-paired-core.txt)

The first implementation uses polynomial residues, the full-to-real trace multiplier and explicit valuation columns. The second uses the tensor basis of primitive powers, the trace of each real basis vector equal to one modulo two, cyclic partial sums for Artin–Schreier equations and the paired basis above. The first computes residues using trace recurrences, the second by roots of unity in finite fields. Both verify the projected initial cuts and tests across all centers. The 679 split screens are repeated by bitsets. The two calculations rely on the same mathematical local theorem. They do not constitute independent verification of all upstream proofs.

Run in this directory with Python 3.10+, SymPy and assertions enabled.

~~~sh
python3 -B arithmetic-903.py
python3 -B audit25-679.py
python3 -B geometry25.py
python3 -B paired-core.py
python3 -B audit-paired-core.py
~~~

Lean checks the [field descent](OddCore.lean), [abstract implications](RayCriterion.lean) and [collision algebra](geometry25.lean). It does not yet verify the class arithmetic, geometry, integer computations or the final Lucas conclusion at these supports. The result extends the continuous [draft census](index-census.md) through 1,000. The [uniform obstruction analysis](ray-criterion.md) explains why even perfect coverage of this range does not establish the conjecture.
