# Separating all cutoffs before testing the class group

**Proof draft and finite comparison.** The [first comparison](paired-support.md#6-checks-and-limitations) left 70 supports outside the combined tests. Are we losing the sign information, or does the difficulty come later? For all 70, the sign information alone determines the interval. In fact every two different intervals in the comparison are distinguishable, with the natural identification of the two ends. We can therefore use other information about the class group to settle 21 more supports.

![Conditional coverage on the same 170 supports, adding 13 and then 8 to the earlier 100.](sign-recovery.svg)

## 1. Separate the two uses of unit signs

Use the notation of [the trace argument](paired-support.md#1-statement). In particular $N>30$ is composite, squarefree and prime to six, $q$ is its largest prime, $M=N/q$ and $G=(\mathbb Z/N)^\times/\{\pm1\}$. Let $R$ be the space of sign rows of the circular units indicated there. Write the elements of $G$ as the increasing list of folded unit residues between zero and $N/2$. Put $d=|G|$.

Use all $h\in G$ if $M$ divides neither $q-1$ nor $q+1$. Otherwise use the kernel of projection modulo $M$ up to signs. For the indicator $F_k$ of the first $k$ elements define the binary vector
$$
       \mathcal S(k)=\left(\sum_{x\in G}u(x)(F_k(x)+F_k(hx))\right)_{u\in R,\,h\ {\rm allowed}} .
$$
The ends $0,d$ always agree. Call the test separating when $\mathcal S$ is injective on $0,\ldots,d-1$. It suffices to compare a basis of rows. This is a finite condition for each $N$. The construction is related to the [earlier spacing bound](spacing.md), which by itself only gives a minimum distance between collisions.

Let the coefficients be admissible as in the trace argument, now allowing any parity with $Q\not\equiv 2\bmod4$. Take $n=N,2N$ with $s=1,-1$ respectively. Let $c=0$ when $PQ$ is even, otherwise $c=\pm1$ with $c\equiv sQ\bmod4$. Put
$$
   D=P^2-2Q-sQ\eta_1,\qquad Z=D/(1+c\eta_1).
$$
At a failure the [local argument](matched.md#1-the-parity-of-a-returning-prime) gives even valuations for $hZ/Z$ for each allowed $h$ and unramifiedness at two. Thus its real signs pair to zero with the unit rows by Hilbert reciprocity. Up to a constant the signs of $D$ form a prefix of length $k$. The signs of the reference denominator are also a prefix up to a constant, with length $k_0$ given by the number of folded units below $N/3$ at $c=1$, below $N/6$ at $c=-1$ and zero at $c=0$. This gives
$$
                          \mathcal S(k)=\mathcal S(k_0).
$$
Under separation $Z$ has constant sign and the return parity lemma applies. In particular, for **odd $P,Q$ and real roots** a failure is impossible. Indeed $|P^2/Q-2|>2$, so $D$ has constant sign, whereas both reference cutoffs are strictly internal, using the units $1$ and $(N-1)/2$. For complex roots the reference can be attained. With even $PQ$, exterior cutoffs are themselves the reference.

No requirement on the membership of $e_1+e_2$ in the sign space was used. For the ratio argument of [§4](paired-support.md#4-recovering-a-square-ratio-from-failure) we can now start at the point where $(1+h)y$ is an ordinary unramified character for every $h$. We next weaken the second use of the sign space.

## 2. Adding rows invisible to ordinary characters

Return to the coefficient and parity choices in [the trace argument](paired-support.md#1-statement), and assume separation. Let $C$ be its ordinary unramified character space and suppose $C^G=0$, for example by [inertia](paired-support.md#5-a-local-sufficient-condition-for-the-fixed-space-to-vanish). Enlarge $R$ in two ways.

* Include the indicators of cosets of the odd-order subgroup $H$ of $G$, meaning all elements of odd order.
* For any prime $\ell\equiv1\bmod4N$ and choice of primitive $N$-th root in its residue field, include the bits testing whether each conjugate of a circular unit is a nonsquare at this place.

If $\delta=e_1+e_2$ belongs to the enlarged span then the same square ratio is forced. In particular a nonzero trace in the earlier test proves the witness claim.

Indeed each coset sum kills $C$. The image of the subgroup sum lies in $C^H$, on which $G/H$ acts as a finite abelian two-group. A nonzero such space would contain a nonzero fixed vector. One can apply the [commuting operator argument](paired-support.md#4-recovering-a-square-ratio-from-failure) with $(1+g)$ nilpotent because the order acting is a power of two. This contradicts $C^G=0$.

For each finite row the nonsquare bit kills $-1$ since $\ell\equiv1\bmod4$. By [polarization](polarization.md#1-the-statement) its reversed row times $(1+g)^3$ annihilates ordinary classes modulo doubles for every $g$. Dualizing gives the forward row on $C$ up to translation. Thus all the added rows satisfy the same relation needed for the sign rows. It follows as before that $\delta C=0$ and then $\delta y=0$. This reasoning uses the class group only after the sign comparison has made all conjugate ratios totally positive.

[CommonKernel.lean](CommonKernel.lean) checks the common-kernel step for commuting operators cubing to zero on a stable space. Apply it to $\delta C$ with $D_g=1+g$. From **../../lean** run **lake env lean -DwarningAsError=true ../lucas-frontier/sieve/CommonKernel.lean**. Lean 4.24.0 reported only propext, Classical.choice and Quot.sound. The arithmetic hypotheses remain on paper.

## 3. Reproducing the comparison

Consider the same 170 eligible $N\le1200$ as before. Run **python3 audit_paired_support.py** followed by **python3 audit_sign_recovery.py** with SymPy. The [second script](audit_sign_recovery.py) uses the first script's 70 remaining supports. For every allowed multiplier it updates the partition of cutoffs by adjoining the cumulative differences of the columns of a sign matrix and its translate. It may stop once the partition consists of singletons. For the 70 remaining supports it also checks the reference at one third directly by moving the prefix instead of the row.

All 170 separate. In particular the real-root odd-coefficient conclusion in §1 applies to both index parities, also after [sampling](index-reduction.md) at any stride supported on $2N$ when the tested index is $2N$, or on $N$ for the odd index. In both cases the stride is prime to three, so the new coefficients remain odd. This finite comparison is a diagnostic and carries no claim of a new real-root range.

For the complex-root comparison we keep $P,Q$ odd and the index choices $NL$ for $Q\equiv5\bmod8$ and $2NL$ for $Q\equiv7\bmod8$, with all primes of $L$ dividing $N$. The trace and class arguments give the following additions.

| Method | Added | Total of 170 |
|---|---:|---:|
| Earlier union of three tests | 100 | 100 |
| Separation, sign rows and coset sums | 13 | 113 |
| Additional finite rows | 8 | 121 |

The thirteen supports are 55, 259, 295, 299, 371, 395, 583, 695, 799, 895, 943, 1043 and 1139. For the remaining eight the last auxiliary prime used is shown below. All tested primes up to and including that one are allowed in each calculation.

| $N$ | 77 | 319 | 551 | 667 | 707 | 899 | 985 | 1195 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\ell$ | 617 | 1277 | 4409 | 26681 | 5657 | 7193 | 11821 | 14341 |

Use the first four primes of the form $4Ni+1$ for $1\le i<50$, or all if fewer exist. For each $f\mid N$, $f>1$, the row for $E_v$ at $x$ is the sum modulo two of the nonsquare bits of $1-\zeta_f^{vx}$ and $1-\zeta_f^x$. The omitted root of unity is a square by odd order. The script uses the least primitive generator modulo $\ell$ raised to $(\ell-1)/N$. Cosets of $H$ are grouped by raising to the odd part of $|G|$.

The other 49 supports are misses of this combination of tests. An arbitrary number of prime divisors is allowed by the criteria, but the verification of separation here is finite. Even universal separation alone would still leave the class and trace steps in the complex case. No priority claim is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and writing.
