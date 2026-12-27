# Which domino results were already known?

**New draft.** The [reduction to 53](lift53.md) and [complete divisor calculation](all-widths.md) now propose the full classification for all widths. This extends the claims to review. The literature limitations below still apply.

**Priority review, 27 December 2026.** A reduction to 7/8 of the usual order means a 12.5% saving in recurrence order. It leaves every tiling count unchanged. Throughout, k is the width and n=k+1.

## What to credit

| Source | Finding and relevance |
|---|---|
| [Klarner and Pollack, 1980](https://doi.org/10.1016/0012-365X%2880%2990098-9) | Early fixed-width calculations. Guo and Tao credit them with widths 1–8 in Remark 5. |
| [Stanley, 1985](https://doi.org/10.1016/0166-218X%2885%2990042-3) | The explicit denominator Qₖ and the original conjecture that it always has distinct roots. Guo and Tao's Remark 2 credits Stanley with the minimum-order equivalence and the simplicity of the reduced denominator. |
| [Karavaev and Perepechko, 2013, as cited by OEIS](https://oeis.org/A241908) | The OEIS entry reports generating functions through width 27, including widths 13 and 27. The entry concerns even lengths at width 13. We could verify the [OEIS record](https://github.com/oeis/oeisdata/blob/main/seq/A241/A241908.seq), but could not inspect the Russian article or the [linked PDF](https://oeis.org/A241908/a241908.pdf). The record alone does not specify reduced degrees. |
| [Xuejun Guo and Zhengyu Tao, 2026, v1](https://arxiv.org/abs/2605.28195v1) | Theorem 4 disproves Stanley's original conjecture in two infinite families. **Remark 5 explicitly gives a degree-16 gcd at width 13**, leaving 128−16 = 112. Question 8 and Conjecture 9 describe the positive identities, including all four proposed primitive ones. Conjecture 10 predicts the two progressions of repeated roots. |
| [Earlier prime-power draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e9d5af7140553f0be2b90222a9e09d60365abed4/research/major-open-problems-2026-12-16/algebra/robinson-pell-primitive-squares-stanley-dimer-prime-power.md) | Claims exact orders at prime powers and twice odd prime powers in n, including **7/8 explicitly for n=2·7ᵃ**. Also claims irreducibility for odd prime powers away from 7, and a nonsquare bound when m/rad(m) > φ(rad(m)). These overlap several earlier notes in this repository. |
| [Earlier stabilization draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/413bf3a1c4bfdb5debc8e2d0a35ccc6c24daabfd/research/major-open-problems-2026-12-16/combinatorics/stanley-dimer-recurrence-prime-support-stabilization.md) | Claims an effective modulus D_S for each fixed finite prime set S. Its theorem includes inheritance of all positive identities and of normalized recurrence order on that set. The modulus can depend on S. |

For Guo and Tao the comparison used the v1 text in a [public transcription of Remark 5](https://github.com/twenhui2-afk/daily-paper-reader/blob/a66fc25672d9f8c05dd6b856433bae33321bf710/docs/202606/01/2605.28195v1-counterexamples-to-stanleys-conjecture-on-dimer-coverings.txt#L211-L247) and [Section 3](https://github.com/twenhui2-afk/daily-paper-reader/blob/a66fc25672d9f8c05dd6b856433bae33321bf710/docs/202606/01/2605.28195v1-counterexamples-to-stanleys-conjecture-on-dimer-coverings.txt#L559-L645). The two GitHub drafts above carry [source dates of 18 December 2026](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/integration/campaign-dec16/source-dates.tsv), earlier than our corresponding December 27 commits. Commit dates alone do not prove when a draft became public. We have not refereed those drafts.

## The proposed difference

The four order fractions 1, 7/8, 3/4 and 21/32 follow by [counting](orders.md#4-count-the-images) from Guo and Tao's Conjecture 9, with their parity rule. The four fractions should not be presented as an independent discovery of the underlying prediction. The implication in the other direction should not be assumed. An order count alone does not identify every individual relation.

Our [finite reduction](lift.md) proposes **one explicit modulus for all n simultaneously**, regardless of the set of prime factors. The [sharper bound](lift317.md) uses no primes above 317. The [further computer-assisted bound](lift97.md) lowers that ceiling to 97. The [four- and five-prime application](four-primes.md) would establish the primitive-identity classification in its stated range, and hence the quantitative consequences. These are the results to scrutinize for correctness and priority.

The comparison is incomplete. We did not have full scholarly search or the Russian article for this pass. Related work may use the language of transfer matrices, dimer generating functions, cyclotomic integers or multiplicative relations among algebraic numbers. No global priority claim is made.

## A direct comparison at width 13

Let A(t) count 13 by 2t tilings and F(x)=Σ A(t)xᵗ. The generating function for *all* lengths is F(x²), because every odd-length count vanishes. If F=P/Q in lowest terms, P(x²) and Q(x²) remain coprime by substituting in a Bézout identity.

| Index | Numerator degree | Denominator degree |
|---|---:|---:|
| Even lengths only | 55 | 56 |
| All lengths | 110 | 112 |

Run `node dominoes/width13.js` to compute both polynomials in ascending order for the first row. The reduced denominator begins 1 − 2840x + 2828192x² − 1385198072x³. All 13 listed terms agree with the sequence data in OEIS A241908. This is our calculation for comparison with prior work.

The [program](width13.js) uses z = exp(2πi/14), working modulo Φ₁₄. For each j from 1 to 6 put Bⱼ = 4+zʲ+z⁻ʲ. The even-length factors of the [rectangle formula](stanley.md) start at 1 and Bⱼ−1 and satisfy the recurrence f(t+2)=Bⱼ f(t+1)−f(t), since the two bases are reciprocal with sum Bⱼ. Multiplication gives A(t). The analogous recurrence starting at 2 and Bⱼ gives the power sums for a pair of bases. Multiplying these and subtracting the contribution of the three odd indices once models the duplicates from the seventh identity. Newton's identities give a candidate Q.

Two checks certify that candidate independently of the guess about duplicates. The classical six-factor product gives a proper rational function with denominator degree at most 64. Agreement with the proposed proper fraction through 120 coefficients forces equality, since the cross-multiplied difference has degree at most 119. A 56 by 56 Hankel matrix of the A(t) has full rank modulo 1009 by elimination, hence also over the rationals. A smaller reduced denominator would make its columns dependent. Thus the degrees above follow.
