# Four and five primes, including the primitive identities

**Later work.** The [all-width draft](all-widths.md) proposes a proof of the complete subset classification and minimum order. This page records an earlier step.

**Proposed computer-assisted result.** For a rectangular domino board let k be the width and n=k+1. Either of the following hypotheses suffices, with no bound on exponents.

1. At most four distinct primes ≤ 317 divide n.
2. At most five distinct primes ≤ 97 divide n.

The first route uses a simpler algebraic proof. The second covers a larger family, including every n with at most five distinct prime factors and any number of additional primes above 97.

Under these hypotheses the only primitive positive subset identities are the four specified by [Guo and Tao, Conjecture 9](https://arxiv.org/abs/2605.28195v1), when the corresponding fractions are present. In particular Conjecture 10 holds in this range and the minimum recurrence order is

    2^ceil(k/2) × (7/8)^[14 divides n] × (3/4)^[30 divides n].

The [multiplicity counts](orders.md#how-many-times-does-each-root-occur) apply as well. The fractions are consequences of the previously conjectured identities. See the [priority review](priority.md). The unrestricted conjectures remain open here.

![Board width examples for the two exceptional divisors](widths.svg)

## What to keep when reducing n

Start with the [direct reduction](lift.md). Lower the bound to 317 by the [path argument](lift317.md). For the second route apply the [additional direction test](lift97.md). Write B for the chosen product. Its factor at 2 is 2¹⁵. For each odd prime p up to the chosen bound, retain the largest pᵃ for which **p^(a−1) ≤ 317**. In the second route only the list of primes shrinks. The exponent rule stays the same.

```text
       n         2²⁰ × 3⁸ × 5 × 7 × 11 × 101 × 1009
                  ↓     ↓    ↓   ↓    ↓    ↓      ↓
 gcd(n,B₉₇)      2¹⁵ × 3⁶ × 5 × 7 × 11 ×  1  ×   1
```

In the example both divisors occur and the order fraction is 21/32. The tests are finite because only fractions with denominator dividing g=gcd(n,B) can enter any relation after cancellation. Adding back other fractions gives disjoint scaled copies of the list, and g has the same parity and divisibility by 7 and 30 as n.

| Reduction | Digits of B | Primes | Available individual prime powers |
|---|---:|---:|---:|
| Original | 850 | 168 | 366 |
| 317 | 273 | 66 | 155 |
| 97 | 85 | 25 | 73 |

## Certifying the remaining divisors

Apply the [norm criterion](orders.md#1-a-sufficient-hypothesis-on-n) to g. Each divisor m of g uses at most four or five primes respectively. Use the [same quadratic-character test as for three primes](three-primes.md#a-finite-calculation), with order 2 omitted because there is no half-range index, and 7 and 30 reserved for the known identities.

For mixed m put r=rad(m), v=m/r and let q be the largest prime of r. To certify the norm Lₘ is a nonsquare, find an odd prime ℓ for which the product of the characters of the Pell numbers P(ve) over all e dividing r is −1. If r/q divides q−1 or q+1 also certify qLₘ by including the character of q. A zero factor is inconclusive. The need for the possible second check follows from [the local prime argument](support.md#4-certifying-all-exponents-at-once). In the five-prime row r/q ≥ 210 and q ≤ 97, so this extra check is never needed.

| Bound | Distinct primes in m | Tested | Required second check | Largest witness prime |
|---|---:|---:|---:|---:|
| 317 | 1 | 153 | — | 37 |
| 317 | 2 | 11,738 | 3,585 | 101 |
| 317 | 3 | 579,509 | 24,236 | 211 |
| 317 | 4 | 20,995,717 | 29,574 | 263 |
| 97 | 1 | 71 | — | 37 |
| 97 | 2 | 2,472 | 1,377 | 89 |
| 97 | 3 | 52,085 | 8,048 | 137 |
| 97 | 4 | 770,745 | 6,660 | 211 |
| 97 | 5 | 8,557,101 | 0 | 293 |

The counts for different bounds overlap. For a check on enumeration, if p occurs in B to exponent aₚ, the coefficient of Xʲ in ∏(1+aₚX) counts all divisors with j prime factors before omitting 2, 7 and 30. In particular it gives 20,995,717 and 8,557,101 for exactly four and five primes respectively.

## Why this gives the primitive identities

Cancel common terms from the two sides. Give each remaining index exponent +1 or −1, and give unused indices exponent zero. An identity is primitive if it contains no nonempty proper subidentity. By [the square-class separation and interval check](orders.md#2-the-exceptional-orders), the only possible nonzero exponents are in the following two blocks. All exponents after substitution of the known identities must vanish.

* At sevenths, in numerator order 1,2,3 write the vector as (a,b,c). We have a+b=a+c=0. Up to switching sides the unique nonzero vector is (1,−1,−1).
* In numerator order 1,7,11,13,10 over 30 write the vector as (a,b,c,d,e). We have a+c=b+d=a+b+e=0. Up to switching sides the nonzero possibilities for (a,b) are (1,0), (0,1) and (1,−1). Equal nonzero signs would require |e|=2.

Thus, with c(t) as in [the product formula](stanley.md), we obtain exactly

    c(1/7)  = c(2/7)c(3/7)
    c(1/30) = c(11/30)c(1/3)
    c(7/30) = c(13/30)c(1/3)
    c(1/30)c(13/30) = c(7/30)c(11/30).

Each displayed identity is primitive because none contains another after allowing reversal. A relation using both blocks decomposes into one from each block. This proves the asserted restricted form of Conjecture 9. The sign requirement and the two bit counts in [the order proof](orders.md#4-count-the-images) give the conclusion for signed roots and the recurrence.

## Replay and coverage

Use Node.js 18 or newer from the repository root. The programs are separate from the repository-wide Python checks.

```sh
node dominoes/orders.js
node dominoes/four-primes.js
node dominoes/replay-four.js
node dominoes/coverage-four.js

node dominoes/directions.js
node dominoes/five-primes.js
node dominoes/replay-five.js
node dominoes/coverage-five.js
```

The [four-prime](four-primes.js) and [five-prime](five-primes.js) checks use recurrence tables. The replays for [exactly four](replay-four.js) and [exactly five](replay-five.js) primes use matrix powers, Euler's criterion and a different order of enumeration. In both sweeps v ≤ 16,384 × 317⁴ < 2⁵³. Subsequent index products use modular reduction before further multiplication. The programs never need the entire integer m.

The [317 coverage](coverage-four.js) and [97 coverage](coverage-five.js) calculations follow the [earlier counting method](three-primes.md#how-much-does-this-cover-among-all-widths). Each first counts all n with at most the indicated number of small primes. It then adds the disjoint cases with more small primes but g ≤ 1,000,000, using the previous finite sweep. Percentages below are rounded down.

| Bound | Exact order from small-prime count alone | Exact order combined | Simple roots combined | Repetition test combined |
|---|---:|---:|---:|---:|
| 317 | 96.6174% | 97.8175% | 88.6340% | 98.6340% |
| 97 | 99.7142% | 99.7647% | 89.9158% | 99.9158% |

The last column includes the known 10% with repetitions, even when the exact order has not been determined. It is a lower bound on coverage of the yes/no assertion. It is not the percentage of simple roots. By [inheritance](inheritance.md) even a single exception would force a positive gap below 90% simple widths.

These are proposed computer-assisted results, not external verification. The most important steps to review are the two lift refinements, the completeness of the direction search and the separation of the exceptional orders.
