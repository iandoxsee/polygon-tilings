# Two primes, three primes and unrestricted large primes

**Proposed computer-assisted theorem.** Write n = k+1 for board width k ≥ 1. Suppose at most three distinct primes **at most 1,000** divide n. Allow arbitrary exponents and any number of additional primes above 1,000. Then the minimum domino recurrence order in the length is

    2^ceil(k/2) × (7/8)^[14 divides n] × (3/4)^[30 divides n].

In particular, this gives the [Guo–Tao repetition criterion](https://arxiv.org/abs/2605.28195v1) for **every** n = pᵃqᵇ or pᵃqᵇrᶜ with primes p,q,r. The [root multiplicity table](orders.md#how-many-times-does-each-root-occur) holds throughout the stated range. This is a research draft, with no claim to have resolved the unrestricted problem.

![Examples of the two exceptional divisibility tests](widths.svg)

## How the reduction works

For example, start with n = 2²⁰ × 3⁸ × 5 × 1009 × 1013. The [direct algebraic argument](lift.md) leaves just g = 2¹⁵ × 3⁷ × 5. Here 1009 and 1013 are primes above 1,000.

```text
   n       2²⁰     3⁸      5       1009     1013
            ↓      ↓       ↓         ↓        ↓
   g       2¹⁵     3⁷      5         1        1
```

The omitted positions in the product expansion contribute independent binary choices, each doubling both the list size and the number of distinct bases. The retained positions account for every possible coincidence. Here 30 divides g and 14 does not, so three quarters of the original order remain.

In general let B be the integer in the [finite reduction](lift.md), and g = gcd(n,B). That argument shows that the normalized order and normalized multiplicity counts are unchanged by replacing n by g. The two divisibility tests are unchanged too, since 210 divides B. If g=1 there are no relations. Otherwise it remains to apply the [norm criterion](orders.md#1-a-sufficient-hypothesis-on-n) at g.

## A finite calculation

It suffices to check all divisors m of B with at most three distinct prime factors. This list contains all divisors of every g under consideration. There are 366 permitted prime powers including all admissible exponents, from 168 primes. The mixed case m=30 uses the two thirtieth identities in [the order argument](orders.md#2-the-exceptional-orders). Use the Pell sequence P and companion X in [the norm formula](README.md#1-a-way-to-remove-indices).

For the 364 prime powers m = pv other than 2 and 7 the primary checker tests Lₘ = P(pv)/P(v) directly. The order 2 has no index in the half-range and order 7 uses the known seventh identity. For odd p, Lₘ is odd and prime to p since odd-index Pell numbers are odd and P(pᵇ) ≡ 8^((pᵇ−1)/2) modulo p by Frobenius. Test Lₘ for nonsquareness. For p = 2 the doubling formula gives Lₘ = 2X_v with X_v odd. Here test 2Lₘ for nonsquareness to force a prime of odd valuation away from 2. In both cases a negative quadratic character as below suffices. The largest witness prime is 67. This finite proof does not require the general prime-power estimates.

For each remaining mixed order m write r for its squarefree radical, v = m/r and q for the largest prime of r. The [support argument, Section 4](support.md#4-certifying-all-exponents-at-once) proves that the norm Lₘ is odd and its only possible common prime with m is q. Even that requires r/q to divide q−1 or q+1. Thus a sufficient test for an odd valuation at an odd prime away from m is to rule out a square for Lₘ, and also for qLₘ when that divisibility permits it.

For each required multiplier d = 1 or q, find an odd prime ℓ such that

    χℓ(d) ∏_{e dividing r} χℓ(P(ve)) = −1,

where χ is the quadratic character and P is the Pell sequence. This proves dLₘ is a nonsquare by the Möbius formula, since every sign in a denominator equals its own inverse and a zero prevents certification. The two tests can use different primes.

| Distinct primes | Mixed orders tested | Also required qLₘ test | Largest witness used |
|---|---:|---:|---:|
| 2 | 66,475 | 10,152 | 127 |
| 3 | 7,989,001 | 83,140 | 227 |

The mixed counts omit only m=30. In particular powers of 2, 3 and 5 together with radical 30 are covered whenever m > 30. The result follows by applying [the exceptional-order and bit calculations](orders.md#2-the-exceptional-orders) to g.

## Reproduce

From the repository root run the following with Node.js 18 or newer.

```sh
node dominoes/three-primes.js
node dominoes/replay.js
node dominoes/orders.js
node dominoes/coverage.js
```

* [Primary check](three-primes.js) builds the list of individual prime powers and combines two or three with different bases. It marks squares and generates Pell periods by iterating the recurrence to the initial pair. It reduces indices during multiplication.
* [Second check](replay.js) independently enumerates the exponents by recursion. It computes Pell residues by matrix powering and tests the period by verifying that the matrix power is the identity. It compares numerator and denominator characters using Euler's criterion.
* [Order check](orders.js) includes the residual relation calculation for the exceptional small orders. Its separate million-order sweep is unnecessary here.
* [Coverage](coverage.js) gives the proportions below.

No program needs to form the full mixed order, which can exceed JavaScript's exact integer range. The largest possible v is at most 16,384 × 1,000². For the primary checker each Pell period is at most ℓ² by the number of states and invertibility of the recurrence. Residue times prime is bounded by 2,000² × 1,000. The replay uses smaller moduli. All these integer operations fit below 2⁵³.

## How much does this cover among all widths?

The condition depends only on divisibility by the 168 primes at most 1,000. Over one period of their product the Chinese remainder theorem makes those divisibility events independent, with probabilities 1/p. The [integer calculation](coverage.js) separates the 210 residue classes modulo 2×3×5×7. For the remaining primes it multiplies the polynomials (p−1)+X, retaining degrees zero through three. The coefficient of Xʲ counts residue choices divisible by exactly j of those primes.

* The exact order formula is covered on at least **84.2734%** of all widths in the limiting count.
* Within this family the provably simple widths account for at least **79.4770%** of all widths, assuming the proposed proofs.
* The [known repetitions](inheritance.md) already cover **10%** of all widths, disjoint from the simple widths. Thus the yes/no repetition criterion is covered on at least **89.4770%**.

The same algebraic reduction lets us combine these results with the [earlier million-order sweep](orders.md#5-check-the-norm-hypothesis). Count the further cases where g has at least four distinct primes and g ≤ 1,000,000. Each divisor g of B accounts for exactly φ(B/g) residue classes of n modulo B, by writing n = gt and requiring gcd(t,B/g)=1. The second part of the checker starts with weight φ(B). At each increase in the exponent of p in g it divides the weight by p, except at the last possible increase, when it divides by p−1. These disjoint extra cases give the following combined coverage.

| Conclusion available | Lower bound on the fraction of all widths |
|---|---:|
| Exact minimum order | 92.9070% |
| Simple roots | 84.5381% |
| Correct yes/no test for repetitions | 94.5381% |

These are lower bounds on coverage, rounded down. The algebraic reduction would make the actual simple-root density a periodic count, still unknown here. Proving that density is exactly 90% would settle the unrestricted repetition question.

## Scope of verification

The two implementations test the same arithmetic criterion. They can catch programming errors in one another, but both depend on the same mathematical reasoning. The cyclotomic reduction, the norm criterion and the exceptional identities require separate review. No claim of priority is made.
