# Quarter signs and primitive divisors of odd multiplicity

[Research report](parallel.md) · [Check log](parallel-checks.txt) · [Lucas frontier](../README.md)

These proof drafts investigate Granville’s question for Lucas sequences. A witness is a prime away from the discriminant that first divides the sequence at the specified index and occurs there to odd order. **The general question and two index classes at the square class of 15 remain open.** The arguments use the project's written results at [a526915](https://github.com/iandoxsee/polygon-tilings/tree/a526915/working-notes/lucas-frontier). The drafts and supporting code were developed with OpenAI Codex and need independent review.

## Two ways to go beyond one large factor

[Composite orders](rough-order.md) gives a sign test at almost every prime level for lists drawn from a large set of smaller primes. The assertion for any **prescribed** list at almost every prime level assumes GRH. [Checks](rough-checks.txt).

[The coefficient sieve](box-sieve.md) fixes either coefficient and varies the other. Outside a set of density zero it treats **every index from 31 through a growing bound**, for either sign of the discriminant. It also treats unrestricted exponents on growing sets of primes using the project's height estimate. The proof applies even where the quarter-sign test misses. [Checks](box-checks.txt).

## Arbitrary prime lists

[One common order](common-order.md) proves a single sign criterion for lists of any length. For a positive proportion of possible largest primes $p$, all smaller index primes and every missing prime up to $p^{1/3}$ are allowed. [The counting argument](common-order-count.md) gives simultaneous results for growing coefficient boxes at almost every starting index and explains why the universal cutoff at 30 requires a complementary argument. [Check log](common-order-checks.txt).

## Coefficient census beyond the original box

[Negating one powered root](signed-stride.md) gives a family with witnesses at every index from 2 for all strides from 4. The [Lean proof](SignedStride.lean) checks the exact transfer. This adds 26 signed pairs to the draft-inclusive census, bringing it to **1,507,704 of 2,433,528**. [The coefficient profile](coefficient-profile.md) proves two different growth rates for the size of the prime lists and explains the conditional limit of five sixths.

## Guide

| Question | Start here |
|---|---|
| How do several missing primes enter one calculation? | [Five ratios](five-ratios.md) and [cyclic recurrences](arbitrary.md) |
| Which supports work simultaneously for many sets of missing primes? | [Density argument](simultaneous-density.md) and [deleting primes of any size](robust.md) |
| How do the sign tests give Lucas witnesses? | [Negative Q](low-turns.md), [Jacobi differences](jacobi-dyadic.md) and [second splitting](audit-transfer.md) |
| Which cases are settled in the drafts for 3 and 5? | [Three](q3.md), [its audit](audit-q3.md), [five](q5.md), [its audit](audit-q5.md) and [the affine certificate](affine5.md) |
| What is known for 7 and 15? | [Seven](leaf7.md), [fifteen](q15.md) and [the isolated pole](leaf15.md) |
| What supports the projective calculations? | [Semiprime reflection](semiprime-proof.md), [distribution](distribution.md) and [character quotients](rank.md) |

[Scaling](scaling.md) records the earlier reduction and census assumptions. The [report](parallel.md) gives the projection before signed strides. The sample counts are separate from the eventual theorems.

## Reproduction

Run from this directory with Python 3.10 or newer, with assertions enabled. The fourteen scripts below use the standard library. The first two projection tests count different ranges of primes. The direct floor checks include every residual two-prime case in the recurrence table.

~~~sh
python3 check_simultaneous_density.py
python3 check_arbitrary.py
python3 check_five_ratios.py
python3 check_leaf7.py
python3 check_leaf15.py
python3 check_low_turns.py
python3 check_jacobi_dyadic.py
python3 reach_census.py
python3 audit_parallel.py
python3 check_common_order.py
python3 check_rough.py
python3 check_box_sieve.py
python3 coefficient_profile.py
python3 check_signed_stride.py  # uses ../census/census.py
~~~

The [15 guide](q15.md#reproduction-and-limits) gives the separate C++17 and GMP instructions for prime deletion. The [earlier check log](checks.txt) includes additional numerical checks. The four Lean files verify selected implications only, with their hypotheses explicit. Run them using Lean 4.24.0 and Std.

~~~sh
lean -DwarningAsError=true QuarterThree.lean
lean -DwarningAsError=true Eleven.lean
lean -DwarningAsError=true QuarterFive.lean
lean -DwarningAsError=true SignedStride.lean
~~~

The finite checks exercise the algebra, exact small cases and supporting computations. The general number theory, analytic estimates and the full Lucas conclusions require mathematical review.
