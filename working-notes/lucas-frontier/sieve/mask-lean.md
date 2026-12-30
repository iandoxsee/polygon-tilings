# Lean checks for the two sign masks and the shallow quartet

These are arithmetic pieces of [the two-mask theorem](two-masks.md) and [the shallow argument](shallow.md). They hold at unbounded sizes. Run `bash verify_mask_lean.sh` in this directory using the repository's Lean project. The script compiles in a temporary directory with warnings as errors. [Recorded output](mask-lean.txt) includes the axiom checks.

## Two masks

* [MaskLink](MaskLink.lean), `nearest`. Given odd $p$, even positive $M$, $0\le n<p$ and $cp\equiv 1\pmod{2M}$, this constructs a signed representative $y$ with $My\equiv n\pmod p$ and $-p<2y<p$. The parity of $|y|$ equals the floor parity in equation (1). The additional lemma `mask_link` identifies that floor parity with the cosine mask at $M=4L$ and odd input to the mask.
* [SignIntervals](SignIntervals.lean), `floor_sum` and `lower_pair`. The first proves the complete-block sum for any positive modulus and coprime multiplier. The second proves odd combined parity of the floor sums for multipliers $c,3c$ on any odd number of consecutive blocks of length $2^v$, $v\ge1$, at arbitrary starting index and with any common nonnegative numerator offset.
* [CosMask](CosMask.lean), `gauss`. For every positive integer $L$ and odd $c$ coprime to $4L$, the number of odd $a$ in $[1,2L)$ with $2L<ca\bmod 8L<6L$ is odd exactly when $c\equiv 3,5\pmod 8$. This includes the permutation of representatives up to sign and the sum-of-squares congruence. The specialization `power_mask` requires only odd $c$.
* [SignBlocks](SignBlocks.lean), `upper_pair`. For any $L=2^v$ and odd $c$, the sum of both masks with multipliers $c,3c$ on the first $(2k+1)L$ odd integers is odd. Reflection pairs the two halves of each full block in reverse order.

For example, take $L=4$, $c=1$. Of the odd numbers $1,3,5,7$ none is in $(8,24)$, while three of their triples are. The pair still contributes odd parity for any odd number of blocks.

The reductions from trace signs to the stated integer inputs, the selection and reindexing of intervals, the choice of modular inverses and the complementation argument remain on paper. The code does not derive a Lucas witness from the mask lemmas.

## Shallow quartet

[ShallowPowers](ShallowPowers.lean) and [ShallowEnd](ShallowEnd.lean) prove the arithmetic implication in §3. In `probes p` the sequence starts at $\lfloor p/2\rfloor$ and at each step halves the even value or halves its difference from $p$ for an odd value. Assume equation (2) for every admissible $2^k<p$, $k\ge1$. For prime $p\ge17$ and $2^K<p<2^{K+1}$, `final_probe` proves
$$
 7p=6\cdot 2^{K+1}+1,\qquad K+1\ge6,\qquad 3\mid K+1.
$$
It also proves admissibility of the next power and odd parity of the folded sum through that index. The proof checks the first two probes, handles $p=17$, rules out intervening collisions, propagates the divisibility, excludes the candidate with coefficient five by factorization, and obtains the final folded value three.

The descent and trace derivation of the probe hypothesis, the identification of this recurrence with folded modular inverses, and the correction count in §4 remain outside these formal results.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematical development, formalization and writing.
