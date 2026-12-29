# Where the three-divisor proof starts and stops in Lean

Suppose we know the sign of the large factor modulo twice the cofactor and the paired comparisons in [§2 of the draft](pair_span.md#2-derivation). Could any cutoff satisfy all three levels? **Lean proves the answer is no when the two chosen primes have product from 21 through 300.** The remaining cofactor, the large factor and the cutoff have no upper bounds.

![Twelve common bits at the three levels for 21](pair_span.svg)

## Statement to inspect

Open [PairTheorem.lean](PairTheorem.lean) at `comparisons_impossible`, in namespace `FirstPrimes.PairSpan`. Take odd squarefree $h$, odd primes $p<s$ with $21\le ps\le300$ and $ps\mid h$, and any integer $q>2$ congruent to $1$ or $-1$ modulo $2h$. Primality of $q$ plays no part here. For every natural number $k$, the proposition `Comparisons h q p s k` is false.

That proposition asks, for each $d=p,s,ps$ and each unit $1<u<d$, for some nonnegative even $t$ with $r=1+tq\equiv u\pmod d$ satisfying the following identity in $\mathbb F_2$. Put $b=h/d$ and $H_w(x)=[2(x\bmod w)>w]$.

$$
\sum_{\substack{0\le i\le k\\(i,h)=1}}
\left(\left\lfloor\frac{ri}{dq}\right\rfloor+
\left\lfloor\frac{i}{dq}\right\rfloor+
\left\lfloor\frac{ri}{d}\right\rfloor+
\left\lfloor\frac{i}{d}\right\rfloor\right)
=\sum_{v\mid d}\left(H_{vq}((br)^{-1})+H_{vq}(b^{-1})\right).
$$

The summand at zero is excluded. Each row may have its own lift. The right side lists the divisors explicitly, including 1. The original Lucas claim needs the additional implication that a missing primitive prime of odd order forces the sign condition and these comparisons. In particular, isolating the returning prime, evaluating the projected reference symbols and passing to this prefix still depend on the arithmetic drafts. The earlier [Jacobi comparison](even-comparison.md) supplies only part of this implication.

## Why a cutoff has just one vector of counts

[PairCut.lean](PairCut.lean) gives a shorter proof of the interval step. Write $i=qA+x$ with $0\le x<q$. For allowed $i$ the parity of the four floors equals $B_{d,u,A}(qi)$ from [§1](pair_span.md#1-the-common-system). In particular it uses $A=\lfloor i/q\rfloor$ **within this block**. Freeze $A$. The expression, including the coprimality filter, has period $h$ in $i$. Two periods sum to zero.

At $i=qA$ and $i=q(A+1)$ the frozen expression vanishes. Indeed $qi$ reduces to $A$ or $A+1$ modulo $d$. At the first position the numerator floors cancel in pairs. At the second, subtracting one from either $u(A+1)$ or $A+1$ cannot change its quotient by $d$ when the position is allowed. If $q=2hc+1$, drop the first position of a complete block. If $q=2hc-1$, append the frozen zero just beyond the block. In either case the rest sums to zero.

Only the last block through $k$ remains. Group allowed positions there by $qi\bmod ps$. Each divisor sees exactly these same counts. This proof even allows $k\ge hq/2$.

## Proof and trust map

* [PairInverse.lean](PairInverse.lean) verifies the least modular inverse search, the lift from $v$ to $vq$, the ordinary and exceptional upper-half formulas, and cancellation at $v=1$.
* [PairTheorem.lean](PairTheorem.lean) translates the cofactor $L=h/(ps)$ into one of the target columns. The two $L=1$ orientations are separate from every $L>1$ residue, including $L\equiv1$.
* [PairCore.lean](PairCore.lean) computes the rows. [PairSpan.lean](PairSpan.lean) proves soundness of the packed binary row operations. Only a zero left side with a nonzero target bit can reject that target. No assertion about completeness of elimination is needed.
* `comparison_of_check` takes a successful Boolean test as a hypothesis. Its [axiom report](pair-lean.txt) lists only the standard three axioms. [PairRange.lean](PairRange.lean) discharges that hypothesis for all 52 pairs using `native_decide`. Consequently `comparisons_impossible` also trusts `Lean.ofReduceBool` and `Lean.trustCompiler`. The finite computation uses Lean's compiled code.
* [Pair19.lean](Pair19.lean) uses explicit rows and `decide +kernel`. For $19\mid h$ and $h/19\equiv\pm3\pmod{19}$, `unbounded19` rules out the level-19 comparisons alone for every $q,k$ as above. This result has no product bound and uses only the three standard axioms. [PairReflect.lean](PairReflect.lean) checks the projection offset and the two reflection identities in the [unrestricted investigation](pair_fold.md), also with the standard axioms.

From this directory, with the [Lean project](../../lean/) and its pinned mathlib dependencies prepared on Linux, run

~~~sh
bash verify_pair.sh | diff - pair-lean.txt
~~~

The script builds the modules in a fresh temporary directory. It compiles the executable definitions to a shared library for the finite range check. No saved table, Python output or prebuilt local proof is an input.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, implementation and exposition. This is a research draft for review.
