# Why 90% would settle the entire repeated-root question

For a board of width k put n = k+1. Call n simple if [Stanley's explicit denominator](stanley.md) has no repeated roots. Sample all n from 2 through X with equal weight.

**Observation.** The following are equivalent, using the known collision families in [Guo and Tao, Theorem 4](https://arxiv.org/abs/2605.28195v1).

1. Their Conjecture 10 holds at every width. There is a repetition exactly when 14 or 30 divides n.
2. The proportion of simple n tends to 90%.
3. Even just the upper limit of that proportion equals 90%.

No prime distribution or Pell estimates are required. This note makes no priority claim.

![Examples of the divisibility tests](widths.svg)

## One collision makes infinitely many more

At parameter n, the product list takes one choice for each fraction j/n strictly between zero and one half. The choices are c(j/n) and −1/c(j/n), with c(t) = cos(πt)+√(1+cos²(πt)). When n is even, include both overall signs.

Pass to any multiple N = tn. Each old position still exists because j/n = (tj)/N. An old sign choice is still available since a multiple of an even integer is even. Hold the new positions fixed, including any newly available sign. That leaves a copy of the old list multiplied by one nonzero number. Thus a repeated entry persists at **every multiple**.

For example the fractions j/7 occur at positions 2j/14. At 7 the two opposite signs in the seventh identity are different. At 14 a new overall sign permits a collision. The implication goes from a collision at n to one at N.

## The density gap

The known repetitions cover a limiting fraction 1/14 + 1/30 − 1/210 = 1/10. If these are all the repetitions, the answer is 90%.

Now suppose n is a counterexample. Its multiples that still avoid both divisors give **additional** repetitions of density

    1/n − 1/lcm(n,14) − 1/lcm(n,30) + 1/lcm(n,210).

This number is at least 1/(2n). For odd n take odd multipliers. For even n, the prime 7 and at least one prime p among 3 and 5 must be missing. Avoid 7 and p in the multiplier, which keeps a proportion (6/7)(1−1/p) ≥ 4/7. Consequently

    upper limit of the simple fraction ≤ 9/10 − 1/(2n).

Even one hidden collision gives a strict gap. This proves the equivalence. Multiplying by arbitrary integers changes the number of prime factors, so the [fixed-count density argument](one.md) does not supply the required limit.

## An analogous test for the exact order

Let ρ(n) be the minimum recurrence order divided by the size of the full product list. By [positivity of the weights](stanley.md) this is the fraction of distinct entries. Fixing all new choices partitions the larger list into copies up to a nonzero multiplier. Their sets of values may overlap. Therefore ρ(tn) ≤ ρ(n).

The [known identities and bit count](orders.md#4-count-the-images) give the unconditional upper bound

    ρ(n) ≤ U(n) = (7/8)^[14 divides n] (3/4)^[30 divides n].

Averaged over a period of 210, U has mean

    1 − 1/112 − 1/120 + 1/6720 = 1321/1344.

If the deficit U(n)−ρ(n) is δ > 0, then every multiple with the same two divisibility statuses has deficit at least δ. For odd n take odd multipliers as before. For even n, avoid 7 if missing, and if 30 does not divide n avoid one missing prime from 3 and 5. This retains at least half the multipliers. Thus the upper limit of the average of ρ is at most 1321/1344 − δ/(2n).

It follows that the proposed exact order formula holds everywhere if and only if the upper limit of the average normalized order is 1321/1344. This is a reformulation. Neither limiting equality is assumed proved.
