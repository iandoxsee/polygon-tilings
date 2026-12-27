# Reducing the possible denominators to a 53-smooth modulus

**Research draft.** This is the algebraic step in the [all-width argument](all-widths.md). It depends on the [reduction to 97](lift97.md) and its predecessors. No Pell estimate enters this step.

Suppose there is a nonempty relation among the positive factors c(t) with exponents in {−1,0,1}. Take n to be the least common multiple of the reduced denominators actually used. We claim n divides

    B = 2^15 · 3^6 · 5^4 · 7^3 · 11^3 · 13^3 · 17^3
        · 19^2 · 23^2 · 29^2 · 31 · 37 · 41 · 43 · 47 · 53.

The [previous argument](lift97.md) gives the exponents through 29 and excludes p > 97. We need to exclude primes 59 through 97 entirely, and squares of primes 31 through 53. The square-root method below treats these together except for one ambiguity at primes occurring just once.

## 1. Two active indices suffice

Let p be a prime in these ranges with pᵃ exactly dividing n. Choose an index i prime to p from the relation. By the [square-class argument](lift.md#1-a-square-forced-by-a-relation) there is a different index j with Y² = dᵢdⱼ in K = ℚ(ζ₂ₙ). As there, zₜ = exp(πit/n), Aₜ = zₜ + zₜ⁻¹ and dₜ = 4 + Aₜ². Use the [same slots as for 97](lift97.md#1-work-modulo-a-prime), with ξ = ζ_{pᵃ}, F = ℚ(ζ_{2n/p}), zₜ = uₜ ξ^{hₜ} and uₜ a root of unity in F. All slots here are modulo p.

We may assume hⱼ ≠ 0. Otherwise dⱼ belongs to F. Choose σ fixing F and acting on ξ by exponent 2 if a=1 and 1+p^(a−1) otherwise. Then

    (Y σ(Y) / dⱼ)² = dᵢ σ(dᵢ).

The p-part of zᵢ² has order pᵃ, and the chosen exponent is neither 1 nor −1 modulo pᵃ. Thus σ(dᵢ) is a different half-range value with active index. Replace j and Y accordingly. The replacement index need not occur in the original relation.

Write A = hᵢ+hⱼ and B′ = hᵢ−hⱼ. The main slots C = {±A,±B′} have size c=4 or c=3. In the latter case one of A,B′ is zero. When naming the two directions below we can swap them or reverse signs, reassigning the corresponding roots of unity too.

Expand Y = Σ yₛ ξˢ with coefficients in the integer ring of F. As in the 97 proof, when a=1 subtract a most frequent coefficient outside C from all coefficients. We have yₛ ≡ [AᵢAⱼ]ₛ modulo 2, using the expansion given by the four products of roots of unity. Thus every nonzero main slot is occupied, with coefficient congruent to a root of unity. Every occupied slot outside C is called an extra and has coefficient 2u with u integral. Products in a slot include the appropriate carry ξᵖ when a>1. It is often convenient to include ξˢ in the term itself when comparing two contributions to the same slot. This preserves absolute values and divisibilities.

## 2. Eliminate the common discrepancy

When a>1 the basis property gives separate coefficient equality in Y² = P, where P denotes the expanded dᵢdⱼ. Skip to Section 3. For a=1 we need only consider 59 ≤ p ≤ 97. All p coefficients of Y²−P are equal to a common δ. We show δ=0.

Use M for mean squared absolute value over embeddings, S = Σ M(yₛ), W = (p−1)M(Y), k=p−c and x for the number of extras. The [variance identity](lift.md#3-why-so-few-coefficients-can-occur) and [trace bounds](lift317.md#1-count-the-occupied-pairs-more-carefully) give, with d=4 or 2 the number of nonzero main slots,

    max(2kx, 4x(k−x)) + dk ≤ W ≤ U,
    U = 36p−8 if c=4,   U = 37p−11 if c=3.

Indeed among the k off-main coefficients the largest multiplicity is k−x. There are at least kx/2 unequal unordered pairs and also at least x(k−x), each costing at least four. Every nonzero main slot differs modulo 2 from every off-main slot. Already 2kx ≤ U < k² implies 2x<k, so normalization is unique. Reality now gives conjugate terms in opposite slots. In case 3, x is even. Comparing all coefficients to the k−x off-main zeros gives

    (k−x) S ≤ U,    S ≥ 4x+d.

A direction is a nonzero slot up to sign. The possible nonzero targets of P are the directions

    2A, 2B′, A+B′, A−B′

with zero discarded. These include all nonzero main-main sums. At any other nonzero slot the only terms which can survive modulo 8 are the following, called hits.

* An extra added to itself contributes 4u².
* An extra and a main slot together contribute 4u yₘ. Include the possible central main slot even when its coefficient might vanish.

All distinct extra-extra pairs contribute multiples of 8. If δ ≠ 0, every nonzero off-target slot needs some representation. If δ is nonzero modulo 8, each needs a hit. If δ is zero modulo 8, a unique hit there must itself be zero modulo 8.

For a unique hit involving a nonzero main slot, yₘ is a unit modulo 2, so u must be divisible by 2. This increases the lower bound on S by at least 12. For a unique diagonal hit, u²/2 integral forces M(u) ≥ 2 by the norm and arithmetic-geometric mean inequality. Its opposite extra has the same cost, increasing the lower bound by at least eight. The diagonal of a central extra is at zero and never tested. We apply each exclusion only if the increased lower bound exceeds U/(k−x). We allow the central main multiplier freely.

[ambiguity.js](ambiguity.js) loops through every x meeting the bounds. For δ ≠ 0 there must be room for p−1 signed nonzero slots. Count at most 8 or 4 signed targets respectively, (c+1)x hits and x(x−1)/2−floor(x/2) distinct extra-extra pairs away from zero. If the count suffices, scale the first nonzero main direction to 1. For c=4 take the other main direction b no larger than its inverse up to sign, by interchanging their roles. Try every set of floor(x/2) remaining directions, including the central extra precisely for odd x. Test one sign of each off-target direction with the rules above, allowing either possibility for δ modulo 8. **No configuration survives.** This finishes the separate coefficient argument.

## 3. A sparse square with no discrepancy

The constant group gives S=36 for c=4 and S≤38 for c=3, by [the constant term calculation](lift97.md#3-the-constant-group). Opposite terms are conjugate, including their ξ powers. Let r be the number of occupied nonzero directions. Each extra direction costs at least eight, so r≤6. At r=6 only case 4 is possible and the center is empty.

[separate.js](separate.js) enumerates 1≤r≤6 for each prime 31 through 97. Scale any occupied direction to 1 and choose the others in increasing order. Try both center occupancies when r<6. The following tests suffice.

### General tests

Count unordered representations of a given nonzero slot by two occupied slots. The counts agree for opposite signs. A direction represented once must be a target, since its contribution is a nonzero square or twice a nonzero product. Try every pair of distinct main directions among those occupied, or a single occupied main direction with the other label zero. The latter case is possible even with unoccupied center.

If any nonzero multiplier modulo p puts all the directions strictly between −p/4 and p/4 in centered coordinates, those coordinates preserve every equality of two sums of two slots. In fact their differences have magnitude less than p. The [Laurent polynomial contradiction](lift.md#5-a-square-identity-that-cannot-hold) applies, since at least one of the sum and difference of the main coordinates is nonzero. This eliminates the entire set. Only r=5,6 remain in the computation.

### Five directions

When c=3, call the nonzero main direction A. Write the main part of AᵢAⱼ using the actual roots of unity, including ξ powers. It has terms w and its conjugate at ±A and D=v+v⁻¹ at zero. The target at A in P is 6wD. Here v is zᵢ/zⱼ or zᵢzⱼ up to inversion, so v≠±1. If D≠0 then D/2 is not integral since all its conjugates have absolute value strictly below one.

A unique representation at A is impossible. For D=0 this follows at once. With the center empty the contribution is divisible by 4, inconsistent with 6wD. With the center occupied the unique pair must be A and zero. Its product has absolute value 3|D| in every embedding. Thus M(y_A)+M(y₀) ≥ 6, by the arithmetic-geometric mean inequality in each embedding and the norm of D. The opposite main term costs at least one more and four extra directions cost 32. This exceeds 38.

For c=4 let w and v denote the prescribed roots at A and B′. Write the actual terms there as αw, βv. Both α and β are 1 modulo 2. In P the diagonal terms at 2A, 2B′ are w², v², and the cross terms at A+B′, A−B′ are 6wv, 6w/v. If targets coincide we add their contributions.

If a cross direction has only one representation, no diagonal can coincide with it. Hence αβ=3 or α times the conjugate of β equals 3. In every embedding |α|²+|β|² ≥ 6. The three extra directions already cost 24 out of 36, so equality must hold everywhere. This excludes a nonzero center and forces |α|=|β|=√3. A second singleton direction is impossible. A singleton diagonal would require magnitude one in place of three. If both crosses are singletons, the two equations force β real and β²=3. But β ≡ 1 modulo 2 implies β² ≡ 1 modulo 4, a contradiction.

Finally, when c=4 and the center is empty, each extra 2u has M(u)≤2. Indeed the other two extra directions and both main directions cost at least 20. Thus u is not divisible by 2. Away from the targets and the doubles of all occupied slots, exactly one extra-main pair would give a term nonzero modulo 8 while all other terms vanish modulo 8. Reject that case.

### Six directions

Here c=4 and all costs are minimal. Every main coefficient and every halved extra coefficient has absolute value one in each embedding, by equality in the norm bound. In the notation above, α and β are each ±1. For instance (1−α)/2 is integral and all its conjugates have absolute value at most one. If it is nonzero, equality everywhere forces α=−1.

Subtract P from the square. The main diagonals cancel exactly. The two main cross differences both have magnitude 4 or both have magnitude 8 according to the sign of αβ. Every extra diagonal and main-extra pair contributes magnitude 4. A pair of distinct extras contributes magnitude 8. In each case the contribution is the indicated integer times an algebraic unit, since a nonzero integral element of absolute value one at every embedding is a unit. Count these terms at each nonzero direction, adding counts also at coincident targets.

A single term of magnitude 4 cannot cancel any number of magnitude-8 terms, by reduction modulo 8. In the absence of magnitude-4 terms a single magnitude-8 term cannot cancel either. The program tries both common cross magnitudes.

## 4. Reproduction

From the repository root, run

```sh
node dominoes/directions.js
node dominoes/ambiguity.js
node dominoes/separate.js
```

The first command is the earlier reduction to 97. The second prints p, c, x, number of configurations examined and survivors for each case reaching enumeration. The third prints p, direction sets, labelings reaching the multiplier test (with early exit on success), labelings needing further tests, and survivors. The last column is zero in every row of both new searches. For example, at 31 the last command gives 3,473 sets, 2,254 labelings reaching the test and 2,177 needing further tests. At 97 it gives 1,729,648 sets and no labelings needing further tests.

Together these exclusions give the claimed B. The distinction between the two searches matters. We have not excluded first powers of 31 through 53 by the slot argument. The [divisor calculation](all-widths.md) handles those primes.
