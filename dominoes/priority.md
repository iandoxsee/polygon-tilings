# Which domino results were already known?

**Updated Pell comparison.** The [Sylvester–Pell literature review](pell-literature.md) records the direct check of Guo and Tao’s v1 PDF, Le’s 2002 square-class result, a recent simple-divisor claim and the eta quotient precedent. The earlier access notes below describe the first search.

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

## Additional findings from the adversarial review

The [working manuscript](manuscript.md) makes a stronger claim about unrestricted integer exponents. This changes the comparison with previous work.

| Earlier source | Overlap and distinction |
|---|---|
| [OEIS A028486, comment dated 28 April 2015](https://github.com/oeis/oeisdata/blob/479d88bfec75753cfb770db20038e606222ac7c1/seq/A028/A028486.seq#L5-L12) | Sergey Perepechko explicitly reports order **120** for the perfect matchings of the cylinder C₁₅ × P₂ₙ, against the usual upper bound of 128. The [jOEIS implementation](https://github.com/archmageirvine/joeis/blob/ff37c7d5ffe0e381fee394e5c6cc874cf42b21b2/src/irvine/oeis/a028/A028486.java#L14-L256) has recurrence data. The example is prior work. The OEIS entry does not state the general odd-circumference rule proposed in Section 5. |
| [July 2026 computation](https://github.com/elementalcollision/leibniz-daemon/blob/f66a37f9c244a32539f0efcc18fa7a33a6c76e2e/docs/results/stanley-dimer-2026-07-05.md#L18-L39) | Reports 112 for width 13 using frontier counts and recurrence reconstruction. This independently corroborates the already known Guo–Tao example. |
| [27 October square-class argument](https://github.com/the-omega-institute/trureturing/issues/22892#issuecomment-6456230338) | Gives the character decomposition of arbitrary integer relations. This step precedes our notes. |
| [28 October denominator argument](https://github.com/the-omega-institute/trureturing/issues/22892#issuecomment-6456990708) | Uses the least common multiple of denominators actually present. It obtains a constraint on the squarefree kernel of the Sylvester–Pell factor for the largest denominator and treats sevenths. The [follow-up](https://github.com/the-omega-institute/trureturing/issues/22892#issuecomment-6457905760) leaves a uniform arithmetic premise open. |
| [December fixed-support proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s1478-stanley-dimer-prime-support/PROOF.md#L87-L101) | Explicitly transfers identities with arbitrary integer exponents. Its [quantifiers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s1478-stanley-dimer-prime-support/PROOF.md#L5-L14) allow the modulus to depend on a fixed finite prime set. The integrated text and the linked research version agree on this distinction. |

**What needs a priority check.** The proposed advances are a single explicit modulus independent of the prime set, the full computation for its divisors, a basis for the entire lattice of relations, and the general formulas for pointwise powers and odd cylinders. For example, the fourth Guo–Tao identity merges two of sixteen choices on four odd thirtieth numerators. At circumference 15 there are three other binary choices, explaining why 128 drops by eight. This explanation is our deduction from the identities. We have not established who first obtained it.

**Search limits.** We checked public GitHub research drafts, issue discussions, the [v1 conjecture source excerpts](https://github.com/Javiops/open-lemma/blob/5408a0cbf662104c285e36740e42342e5dbe356e/catalog/papers/2605/2605.28195.json), the v1 transcription, and OEIS records including [A008555](https://oeis.org/A008555), [A241908](https://oeis.org/A241908) and A028486. We could not verify later arXiv versions, run a full scholarly citation search, or inspect the Russian rectangle and [cylinder](https://www.mathnet.ru/eng/mm3533) papers. Those papers are especially important before any novelty claim. Online timestamps and internal reviews alone do not establish priority or correctness.

## The proposed difference

The four order fractions 1, 7/8, 3/4 and 21/32 follow by [counting](orders.md#4-count-the-images) from Guo and Tao's Conjecture 9, with their parity rule. The four fractions should not be presented as an independent discovery of the underlying prediction. The implication in the other direction should not be assumed. An order count alone does not identify every individual relation.

Our [finite reduction](lift.md) proposes **one explicit modulus for all n simultaneously**, regardless of the set of prime factors. The [sharper bound](lift317.md) uses no primes above 317. The [further computer-assisted bound](lift97.md) lowers that ceiling to 97. The [four- and five-prime application](four-primes.md) is an intermediate step. The [reduction to 53](lift53.md) and [complete divisor check](all-widths.md) are the arguments to scrutinize for the unrestricted claim.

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

## Even cylinders, weighted models and transfer matrices

Perepechko's 2015 comment in [A028487](https://oeis.org/A028487) already gives the even-cylinder upper bound and reports sharpness at circumference 16. [A028485](https://oeis.org/A028485) links a generating function for circumference 14, and [the jOEIS source](https://github.com/archmageirvine/joeis/blob/ff37c7d5ffe0e381fee394e5c6cc874cf42b21b2/src/irvine/oeis/a028/A028485.java) supplies a 52-coefficient recurrence. The [new calculation](spectrum.md) checks minimality there directly and proposes a characterization of the entire family of exceptions.

For the spectrum, the question here is when different mode products give **identical numerical eigenvalues**. The transfer-matrix solution itself is classical. The general [weighted result](weights.md) also needs comparison with work on dependencies among algebraic units and cyclotomic integers of bounded mean square. We have not completed that search. The transfer matrix references at the end of the spectrum note and the Russian cylinder literature need checking before a novelty claim.
