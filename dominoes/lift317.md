# Lowering the prime bound from 1,000 to 317

**Proposed refinement of the [finite reduction](lift.md).** In the definition of B, leave 2¹⁵ unchanged. For each odd prime p ≤ 317 include the highest pᵃ with p^(a−1) ≤ 317. Omit every larger prime. Call this new product B₃₁₇.

Every relation considered in the finite reduction uses only fractions whose reduced denominators divide B₃₁₇. Hence n = width + 1 can be replaced by gcd(n,B₃₁₇) for the normalized order and the root multiplicity proportions. The [four-prime calculation](four-primes.md) uses this bound.

The old proof charged each of six rows the worst possible length. Here rows that reach that length have a very special form. Five of them would force a chain of multiplications by three. The remaining constraint is then too small to close the chain.

## 1. Count the occupied pairs more carefully

Use the notation and argument of [Sections 1–3](lift.md#1-a-square-forced-by-a-relation), taking n to be the least common multiple in a nonempty relation, i an index prime to the excess prime p and j its partner. The case of 2 is unchanged. For an odd p we need to exclude N > 317, with N = p when p occurs once and N = p^(a−1) otherwise. As before, work modulo N, and use a₀ = hᵢ+hⱼ and b₀ = hᵢ−hⱼ. Call their signed slots ±a₀, ±b₀ the main slots.

We claim that the number r of nonzero pairs of opposite slots used by Y or by the main slots is at most six. Furthermore **if r=6, then neither main slot is zero and y₀=0**.

Here is the trace calculation, with T the mean of |Y|² and S the sum of coefficient mean squares. For N=p in the first row of the earlier proof, the three upper bounds for (p−1)T are as follows.

| Case | Main slots | Upper bound |
|---|---|---:|
| Both active, hᵢ ≠ ±hⱼ | Two nonzero pairs | 36(p−1)+28 |
| Both active, hᵢ = ±hⱼ | Zero and one nonzero pair | 37(p−1)+26 |
| Only i active | One nonzero pair | 42(p−1)+16 |

In the first case i,j,i+j,i−j are all active. In the second case only one of i±j is inactive, and its C value is at most 1/2. In the third case j alone is inactive. This gives the table by the trace formula. For the higher-power basis row S=T and the bounds on S are simply 36, 37 and 42, since the active C values are zero.

In the first row of the earlier proof we must normalize the coefficients. Subtract the most frequent value. As before its multiplicity m₀ satisfies m₀ ≥ p−85 and m₀ S ≤ (p−1)T. Thus S < 58 for p>317. This leaves plenty of zero slots outside the main ones. The congruence modulo 2 from the earlier proof therefore applies coefficient by coefficient. At most four slots are main, and every other nonzero coefficient costs at least four in S. Thus there are at most 18 nonzero coefficients, so m₀ ≥ p−18. Inserting this into the table gives

    S < 40,   S < 40,   S < 46

respectively. The same strict bounds hold in the higher-power row.

In the first case, the four main coefficients of AᵢAⱼ are roots of unity, so each corresponding coefficient of Y must be nonzero by the congruence. In the last case the two main coefficients are Aⱼ times roots of unity in the coefficient field, since hⱼ = 0 modulo N. Here Aⱼ is not divisible by 2. Otherwise Aⱼ/2 would be a nonzero algebraic integer with all conjugates of absolute value strictly less than one, contradicting the norm bound. Strictness holds since zⱼ has order greater than two. Thus in this case both main coefficients of Y must again be nonzero.

* In the first case r ≥ 6 costs at least 4+4×8 = 36. An extra pair would cost eight more, and a nonzero central coefficient would cost four more. Neither is possible.
* In the second case six pairs would require five additional pairs costing 40 by themselves, impossible.
* In the third case r ≥ 6 costs at least 2+5×8 = 42. Again neither another pair nor a nonzero central coefficient fits.

This proves the claim. The at most 13 occupied slots still give separate cancellation in each residue group in Section 5 of the original proof, since 13²+9 < p when p>317. In the higher-power row this follows from the basis property regardless of the size of p.

## 2. Use the structure of large rows

Use [the integer-exponent lift](lift.md#4-replace-the-residues-by-integer-exponents) with just one change. If r = 6 omit the zero slot from the allowed sums. It is absent from Y and the main slots by Section 1. The constant term of the product still uses weight zero, represented by the sum of a slot and its negative. Thus every term still has a two-slot representation.

If the desired lift fails, the Cramer argument implies N divides the absolute value of any nonzero maximal rank minor, since 2hᵢ is a unit modulo N. In rank at most five, Hadamard gives at most 10^(5/2) < 317, a contradiction. We may therefore assume six variables and six independent rows. Let Δ be their determinant. Every row sum is even as no zero slot is used, so Δ is even. As N is odd and divides Δ,

    1,000 ≥ |Δ| ≥ 2N > 634.

A row has sum of absolute entries at most four. A single entry of magnitude four is impossible, as is a row of type (±2,±2), because N is odd and the representative slots are nonzero and distinct up to sign. By parity the only rows with squared length exceeding six have the form

    ±3eᵢ ± eⱼ,   i ≠ j,

where the e's here are coordinate vectors. If at most four rows have this form, Hadamard gives |Δ| ≤ 10² × 6 = 600, a contradiction.

Since 317 < N ≤ 500, this odd prime power is prime or equals 7³ or 19². In particular 3 is invertible. Draw one arrow i → j for each row of the long type. The represented residues satisfy sⱼ = ±3sᵢ modulo N. Each vertex has at most one outgoing arrow and at most one incoming arrow by distinctness up to sign and invertibility of 3. Repeated copies of the same constraint would be dependent.

**Cycles.** If a directed cycle has length b ≤ 6, then (3ᵇ±1)sᵢ = 0 modulo N at its vertices. A nonzero slot forces the underlying prime to divide 3ᵇ−1 or 3ᵇ+1. For b from 1 to 6 the pairs are

    (2,4), (8,10), (26,28), (80,82), (242,244), (728,730).

This excludes all our N except 343, for which b must be 3 or 6. In that case the cycle rows use only cycle columns. Their determinant on those columns has absolute value 3ᵇ±1 by expansion, with at most one factor of 7. The determinant on the remaining rows and columns must then be divisible by 49, yet is nonzero of size at most 10^((6−b)/2) < 49. This excludes a cycle even when a slot is a nonunit.

**Path.** With six vertices and at least five arrows, the acyclic graph must be a single path of five arrows. After sign changes and reordering, the five rows impose the successive constraints x_{i+1}=3x_i. Expanding along the last row gives, up to sign, its dot product with (1,3,9,27,81,243). This follows also by eliminating the last five variables with unit pivots. The last row has squared length at most six and sum of absolute entries at most four. Its dot product has absolute value at most 2×243+81+27 = 594. This contradicts |Δ| > 634.

Consequently the needed integer lift exists. [The original Laurent polynomial contradiction](lift.md#5-a-square-identity-that-cannot-hold) finishes the argument. We have made no attempt to optimize the bound for powers of two.
