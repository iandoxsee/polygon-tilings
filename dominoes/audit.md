# Review of the domino drafts

## Replay of the integrated manuscript

The [manuscript](manuscript.md) now includes the mathematical reductions. We reran the original and alternate lift enumerations, both Pell-based divisor checks, the subset check and the direct board calculations. A [third implementation](cyclo-check.cpp) independently represents a divisor by its radical and quotient, and computes the leading characters of cyclotomic polynomials at split primes. This changes the arithmetic and the way zeros are handled. It shares the mathematical reduction, the modulus and the multiplier criterion with the first two programs.

The first exploratory run of the C++ program stopped at a coverage assertion. The expected generating polynomial still counted the empty support, while the enumeration started at the first nonempty subset. Removing its constant term from the expected histogram fixed the comparison. The full rerun passed, with 247,726,076 orders and 6,093 additional tests. The largest prime completing an order in that run was 3,761.

To repeat the ten computations in the manuscript run `python3 dominoes/check-manuscript.py` with Node.js and GNU C++17. The [output file](manuscript-output.json) provides targets for reproducibility. The older auxiliary subset calculation can be run with `node dominoes/orders.js`. We used Python 3.12.14, Node.js 24.22.3 and GCC 14.2. The finite computations do not verify the mathematical completeness of the reductions. This was an internal audit with Astra. No external referee or proof assistant has certified it.

## Adversarial review of the all-width argument

The target was [revision a524908](https://github.com/iandoxsee/polygon-tilings/tree/a5249084aa0ff72f1b150beb8784f236e973afec/dominoes). We looked for counterexamples, missing cases and places where a weakened implementation could accept an invalid proof. These checks were carried out with Astra using a JavaScript V8 runtime. They are internal checks of a proposed proof. Independent mathematical review is still needed.

### Corrections

* In [the short lift](lift53.md#general-tests), the multiplier has to be **nonzero**. Zero fits any interval but destroys the Laurent polynomial contradiction. The original program already tested only positive representatives from 1 to (p−1)/2. We corrected the text.
* In the older [prime-power note](README.md#3-the-factors-at-powers-of-two), doubling X₄=17 gives X₈=577. The residue modulo 3 changes from 2 to 1. The proof needs only nonvanishing, which survives. This error also affected a later sentence on mixed conductors. Both are corrected. The all-width proof tests prime powers independently and does not invoke this auxiliary congruence.

### Potential points of failure

1. **Cancellation between square classes.** Average logarithms of absolute values of the conjugate relations. The trivial character needs no special exclusion. We checked the positive products, signed bases and parity against the Guo–Tao v1 source. See [prior work](priority.md) for the earlier character argument.
2. **Ramification.** An odd valuation can become even after extending the field. The proof compares different parities in a smaller field first. It uses commutativity of the cyclotomic Galois group. In the lift, reduction modulo two does not assume a reduced quotient ring. A diagonal term with nonzero half coefficient modulo two could still vanish on squaring. The new replay freely permits this for the discrepancy test.
3. **Small determinant and nonunits.** At 2 the order of the proposed nonzero weight modulo N is tested through the residue 2hᵢ. Its additive order N/2 exceeds 4⁷ when N>32,768. For odd N the determinant is even in rank six with the center omitted. The only composite odd prime powers between 318 and 500 are 343 and 361. For 343 a cycle of length 3 or 6 contributes at most one factor 7 and the residual minor has magnitude below 49. No modular inversion of a possibly nonunit direction is needed at this step.
4. **Tight bounds.** The 97 argument in case 3 at p=101 has a margin of just four, with lower and upper values 3,828 and 3,824. The 53 argument uses the sharper bound 37p−11 when exactly one of the two sum or difference indices is inactive. We checked that the replacement of a passive partner needs no support assumption on its replacement.
5. **Twists and coincident targets.** Including the root-of-unity slot factors in each term handles carries in the basis case. A singleton cross cannot coincide with a main diagonal, since that diagonal is already a second representation. The six-direction test adds contributions when targets coincide.
6. **Finite witnesses.** Both implementations passed 247,726,076 divisors and 6,093 extra tests again, with largest witnesses 733 and 1,447 respectively. The totals by support size agree with a separate multiplication of the divisor-count polynomial. The additional prime multiplier is required for mixed orders only in the stated divisibility cases, never for five or more primes. The subset checker also excluded 39,374 nonzero residual exponent vectors.

### Different implementations of the slot searches

```sh
node dominoes/audit-paths.js
node dominoes/audit-ambiguity.js
node dominoes/audit-separate.js
```

* [Paths](audit-paths.js) uses maximal runs of the permutation x ↦ ±3x on directions. At these primes no cycle fits in six vertices. Each long independent row gives a different directed edge. With r vertices and e edges there are r−e maximal runs. Scale the start of a longest run to 1, then choose the other starts in ascending order and allow every length up to that of the first run. Runs cannot overlap or touch. The Hadamard bound limits the number of runs. The replay retained 9,183,486 rooted supports and made 2,269 multiplier tests. Even allowing any four singleton directions, every candidate admitted a short lift.
* [Common discrepancy](audit-ambiguity.js) enumerates signed sums, retaining both b and its inverse. It drops the diagonal rejection and only rejects a unique hit for a multiple-of-eight discrepancy when the hit pairs an extra with a nonzero main slot. Indeed W ≥ (k−x)S + dx by comparing the off-main zeros to all occupied slots and separately comparing the d occupied nonzero main slots to the x extras. If any halved extra were even, then S ≥ 4x+d+12. In the cases reaching enumeration this would exceed the allowed W after substitution by at least 24. Of 37,032,255 configurations none survived. The original check used 19,746,494.
* [Separate coefficients](audit-separate.js) precomputes the nonzero multipliers that work at each direction. It then forms all unordered pairs of actual signed slots, including the center when present. At five directions the singleton-cross test need only use a nonempty center or a singleton diagonal. The case of two singleton crosses can be allowed through this test. There were 5,556,305 sets of directions and 2,504 labelings requiring the final tests, with no survivors.

The replays vary the enumeration and weaken several rejection conditions. They still share the underlying number theory. The [new manuscript](manuscript.md) adds integer exponents, powers of counts and cylinders. Its [small-board checks](moments.js) compute ranks from the boards directly. These extensions should be reviewed separately.

## Earlier reviews

**Subsequent checks.** The [all-width draft](all-widths.md#reproduce-the-computation) adds two slot searches and two implementations of the divisor checks. Inspect the [active-partner replacement, discrepancy and five-direction tests](lift53.md), then check the local norm criterion separately from its implementations. The checks below describe earlier stages.

**Internal review, 27 December 2026.** This review and second implementation involved substantial AI assistance. The results still need external peer review. No formal proof is claimed.

## What depends on what

```text
rectangle product → positive weights → recurrence order = distinct bases
                    known identities → upper bound and density equivalence
square classes → direct finite reduction → replace n by gcd(n,B)
Pell norms + exceptional identities + modular checks → count bases at that gcd
```

The [new finite reduction](lift.md) has no dependency on estimates for the frequency of squares. The [three-prime application](three-primes.md) does depend on the earlier norm and exceptional-order arguments. A failure of the analytic density proof would not invalidate either calculation.

## Mathematical checks

* [Stanley connection](stanley.md). Re-expanded the rectangle factors. The contribution from the negative reciprocal has positive weight. For odd widths the parity filter gives two signs with half weights. Thus distinct bases are precisely the surviving poles after taking reciprocals. The negative-length extension gives the stated two-degree gap.
* [Square classes and norms](support.md). Checked the character averaging after squaring, the use of abelianity before extending fields, and the prime support restriction. An odd valuation in the smaller field need not remain odd in the full cyclotomic field. The argument that separates classes uses the parity **difference** at two conjugate primes in the smaller field.
* [Orders](orders.md). Reviewed the exceptional seventh and thirtieth groups, their signs and the remaining small orders. The distinct-base count needs the half-range of fractions and the extra global sign exactly when n is even. Ignoring parity when applying the discounts would give a wrong result at width 6.
* [Density](one.md) and [all exponents](all-powers.md). Reviewed the auxiliary-prime count, conditioning on residues, successive Cauchy–Schwarz steps, final character bound, sampling argument and large-exponent estimate. The modulus for the new independent factor must be chosen after fixing the shift blocks. The small primes in the Landau count use a cutoff exponent δ < 1/k. Clarifications of both limiting steps and the polynomial degree were added. No substantive gap was identified in this pass. These arguments still merit specialist review, particularly the distribution estimates and character-sum step.
* [Inheritance](inheritance.md). Checked both parity cases for embedding the smaller list and counted all 210 possible remainders. There are 189 simple candidates, the sum of the upper bounds in units of 1/32 is 6,605, and at least 105 of 210 multiplier residues preserve the two divisibility statuses for every starting residue.
* [Finite reduction](lift.md). Reviewed the divisibility by 2 in ramified fields, the normalization when the power basis has one relation, the cost of conjugate pairs, the extra self-opposite slot at 2, and the passage to integer exponents. The main residues are included even when coefficients cancel. This is needed to carry the right side of the square identity through the lift.

## Replay scope

During this review the JavaScript checks ran under V8. Use Node.js 18 or newer from the repository root to repeat them.

| Command | Check reproduced |
|---|---|
| `node dominoes/examples.js` | Distinct counts 8, 112, 24,576 at widths 6, 13, 29 |
| `node dominoes/orders.js` | 39,374 interval exclusions and 921,264 mixed orders through n = 1,000,000 |
| `node dominoes/repeat-support.js` | All 80 residual supports through prime 19 reached zero unresolved |
| `node dominoes/three-primes.js` | 364 prime powers, 66,475 pair orders and 7,989,001 triple orders |
| `node dominoes/replay.js` | Same totals and second-test counts using different enumeration, Pell and character routines |
| `node dominoes/coverage.js` | Exact integer counts for the coverage bounds |

The two finite-order programs share the mathematical criterion. Neither verifies the reduction to that criterion. In a separate exploratory check, the looser odd-prime and exponent bound 4,096 gave 683,113 mixed two-prime orders when powers of two through 32,768 were included. All passed. The published checker uses the smaller determinant bound. The combined coverage was cross-checked by factoring integers up to a million and evaluating the weights directly.

This pass did not rebuild the older C++ period search or the entire repository test suite. It did not independently recheck priority against the full literature. The highest-value review now is the [coefficient count and lifting argument](lift.md#3-why-so-few-coefficients-can-occur).

## Additional review of the smaller bounds

The [317 proof](lift317.md) needs to account for nonunit slots when N is a prime power. The cycle argument separately handles 343. For [the bound of 97](lift97.md), the constant residue group, full-rank argument and path enumeration were checked in a second AI review. The direction test reproduced all three totals. Of 12,269,823 path assignments, 423 reached the short multiplier test and all were excluded.

The [new replay instructions](four-primes.md#replay-and-coverage) include separate matrix-based checks for exactly four and exactly five primes. Their counts agreed with the primary checks, including the second-test counts and largest witness primes. Both coverage bounds were checked again by factoring candidate gcd values up to one million and summing the corresponding totient weights. The [width-13 comparison](priority.md) checked every term listed in OEIS A241908. These are internal checks. See also the [future Lean plan](lean-plan.md).
