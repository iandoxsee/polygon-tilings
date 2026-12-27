# What the prime tests say about Stanley’s domino recurrence

**Later work.** The [all-width draft](all-widths.md) proposes a proof of the complete subset classification and minimum order. This page records an earlier step.

Let aₖ(l) count domino tilings of a k by l rectangle, including the empty rectangle at length zero. Keep the width k fixed and put n = k+1. There are three different questions.

* What is the shortest constant-coefficient linear recurrence in the length?
* When does Stanley’s explicit denominator Qₖ have a repeated root?
* When is Qₖ irreducible over the rationals?

The first two questions are closely related. The third asks more. For example, a polynomial can have all its roots distinct and still factor.

![Widths and the two proposed divisibility tests for repeated roots](widths.svg)

## From the rectangle product to a recurrence

We give the connection explicitly to distinguish the classical input from the proposed extensions. Use the Kasteleyn and Temperley–Fisher rectangle product and the fixed-width viewpoint of [Stanley (1985)](https://doi.org/10.1016/0166-218X%2885%2990042-3). Write h = floor(k/2), and for 1 ≤ j ≤ h put

    xⱼ = cos(jπ/n),    cⱼ = xⱼ + √(1+xⱼ²).

For kl even, the count is a product over j of

    (cⱼ^(l+1) − (−1/cⱼ)^(l+1)) / (cⱼ + 1/cⱼ).

To see this form, the tridiagonal determinant with diagonal 2x and both off-diagonals i = √(−1) has recurrence Dₗ = 2x Dₗ₋₁ + Dₗ₋₂ with D₀ = 1, D₁ = 2x. Its eigenvalue product is over 2x + 2i cos(rπ/(l+1)), 1 ≤ r ≤ l. Pairing r with l+1−r gives the factors 4x²+4cos²(rπ/(l+1)) of the usual rectangle formula. When l is odd, k is even and the leftover factors have product ∏ⱼ 2xⱼ = 1 by the path determinant at zero, or by pairing the positive and negative eigenvalues of the k-vertex path. Solving the determinant recurrence gives the displayed expression. For odd k multiply by (1+(−1)^l)/2 to enforce zero counts at odd lengths.

Expand the product by choosing one of two bases at each position.

| Base for the length power | Coefficient before division by cⱼ + 1/cⱼ |
|---|---:|
| cⱼ | cⱼ |
| −1/cⱼ | 1/cⱼ |

Multiply the chosen bases to get λ. For odd k take both λ and −λ with half the coefficient. This gives M = 2^ceil(k/2) entries counted with multiplicity and a sum of terms w λˡ with **w positive**.

The explicit denominator is the product of the M factors 1−λz. The generating function is a sum of fractions w/(1−λz). Equal bases add positive coefficients, and distinct bases have distinct poles. Therefore the reduced denominator uses each distinct factor exactly once. The minimal recurrence order equals the number of distinct bases, over the rationals as well as over the complex numbers. Indeed a Galois automorphism permutes the x values up to signs. Changing the sign of x negates both roots of T²−2xT−1 as a pair. For even k the product of these signs is +1 since ∏ⱼ 2xⱼ = 1. For odd k the extra overall sign absorbs any change. Thus the lists with and without duplicates are Galois invariant.

In particular the order equals M precisely when the explicit denominator has simple roots. This argument is included as background, with no claim of originality.

## Reciprocity and the numerator

The same expansion explains why the denominator matters even if one starts with a question about the numerator. Let F(l) denote the exponential sum above for **all integer** lengths. This is a formal extension for negative lengths. We have

    F(−1) = 0,     F(−2) = 1,     F(−2−l) = (−1)^(hl) F(l).

Indeed replacing l by −2−l in a single factor multiplies it by (−1)^l. The odd-width parity filter is unchanged. At −1 each factor vanishes, with the filter alone giving zero for width one.

Write the reduced generating function as P(z)/D(z), D(0)=1. Expanding the partial fractions at infinity gives the coefficient of z^(−r) as −F(−r) for r ≥ 1. Thus the first nonzero term is −1/z² and **deg P = deg D − 2**. The same degree gap holds in the unreduced expression. For example at width 13 our proposed degrees after reduction are 110 and 112, compared with 126 and 128 before reduction. This is a direct consequence of the classical formula. The arithmetic work enters in deciding the amount of reduction.

## What our calculations would imply

[Guo and Tao, Theorem 4 and Conjecture 10](https://arxiv.org/abs/2605.28195v1) give the two known sources of repetitions and ask whether there are any others. In terms of recurrence order the proposed rule is

    order < 2^ceil(k/2)    if and only if    14 divides k+1 or 30 divides k+1.

The forward implication is the difficult direction. The [prime support draft](support.md) gives the equivalence for every k through 99,999, every n whose distinct prime factors have product at most 100,000, every n supported on primes at most 29, and every prime power n. The [exact order calculation](orders.md) goes further through width 999,999 and for every n whose prime factors are all at most 19. A factor of 14 in n multiplies the order by 7/8 and a factor of 30 by 3/4, each applied once.

For a concrete comparison use the identity at sevenths cited in [the support argument](support.md). When k = 6, c₁ = c₂c₃. Selecting c₁ and the two negative reciprocals gives base 1. The complementary choice gives −1. These are distinct, and the proposed result gives order 8 even though the polynomial factors. At k = 13 use indices 2,4,6 and hold the other choices fixed. The extra sign for odd width identifies two entries in the expanded list, giving order 112 by [the exact calculation](orders.md).

## A stronger consequence for almost every prime tuple

**Proposed corollary.** Fix s ≥ 1 and sample s distinct primes up to X in order. With probability tending to one, for every n > 1 built from those primes with arbitrary nonnegative exponents, Qₙ₋₁ is **irreducible over the rationals**. Thus the recurrence order is 2^((n−1)/2) on these odd n.

This strengthens the simple-root conclusion of the [all-powers draft](all-powers.md). It builds on the irreducibility direction represented by the odd-prime result of Lagarias in [Guo and Tao, Theorem 6](https://arxiv.org/abs/2605.28195v1). Here is why the stronger claim follows.

1. Use the tuples constructed in Sections 2–3 of the all-powers argument. Their primes exceed 13, and no two satisfy q | p±1. For each divisor m > 1 of n, the norm Lₘ has some odd prime ℓ outside m to odd order, by the mixed-order and prime-power estimates.
2. **In fact ℓ is outside n.** If ℓ divided n, reduce a conjugate of 6+ζₘ+ζₘ⁻¹ vanishing above ℓ. The root z obtained from the primitive mth root retains order m because ℓ does not divide m. Both z and z^ℓ satisfy T²+6T+1 = 0, so z^ℓ is z or its inverse. Thus m divides ℓ−1 or ℓ+1. Any prime q of m now contradicts the pair restriction.
3. Apply the [isolation argument](README.md#1-a-way-to-remove-indices) in K = ℚ(ζ₂ₙ). Each dⱼ = 6+2cos(2πj/n) has a prime ideal of odd valuation where all other d values have valuation zero. In particular the square classes are linearly independent. Adjoining the square roots permits all independent sign flips over K. Since cⱼ = xⱼ+√dⱼ/2, each flip exchanges exactly the two bases in that position.
4. Here n is odd, so k is even and there is no extra parity choice. All 2^h products belong to one orbit. The all-positive product has strictly greater absolute value than any other choice, hence trivial stabilizer under these flips. The orbit therefore has 2^h distinct members. The polynomial is rational, and already over K the flips act transitively on all its roots. This proves irreducibility.

The same deterministic argument works for every set passing the finite criterion in Section 2 of the all-powers note. In particular it applies to the worked example with 317 and 331.

## Further progress and limits

A [separate algebraic argument](lift.md) proposes that the entire collision question depends only on gcd(n,B) for one explicit, very large B. It gives a direct route to simplicity for tuples of primes above 1,000. It does not by itself establish irreducibility. The [sharper computation](four-primes.md) gives the exact order whenever at most five distinct primes up to 97 divide n, with arbitrary other prime factors. Read the [priority review](priority.md) for earlier results including the width-13 cancellation.

[Inheritance of repetitions](inheritance.md) shows why the unrestricted density question is stronger. Even a single unexpected repetition lowers the upper limiting fraction of simple widths below 90%.

The irreducibility result above is a density statement about tuples of primes with a fixed number of entries. It does not imply a density-one claim among unrestricted widths, and it does not decide Conjecture 10 for every width. It also does not settle the general Sylvester–Pell square problem. The analytic and algebraic inputs in the linked drafts require independent review.
