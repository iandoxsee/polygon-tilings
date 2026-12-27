# A finite check lowering the prime bound to 97

**Proposed refinement.** Keep the exponents in [the 317 reduction](lift317.md), but delete all primes above 97. This gives an 85-digit modulus with 25 distinct prime factors. See the [five-prime application](four-primes.md). Here we exclude all primes p ≥ 101 from the least common multiple of denominators in a positive relation. The computation concerns possible supports of a square root, independent of the Pell norm tests.

## 1. Work modulo a prime

Use the [square forced by a relation](lift.md#1-a-square-forced-by-a-relation) and its notation. Suppose p ≥ 101 divides the least common multiple n of the denominators actually used. Choose i prime to p and j its partner with Y² = dᵢdⱼ in K. Let pᵃ exactly divide n. Use ξ = ζ_{pᵃ}, F = ℚ(ζ_{2n/p}), and expand Y as Σ y_s ξ^s over slots modulo **p**, with coefficients integral in F. When a=1 the powers have the single relation summing to zero. When a>1 they are a basis and ξᵖ belongs to F. Write z_t = u_t ξ^{h_t} as in the original proof.

Put A=hᵢ+hⱼ and B=hᵢ−hⱼ modulo p. Let C={±A,±B} and c=|C|. There are three cases.

| c | Situation | Nonzero main slots |
|---|---|---:|
| 4 | hⱼ is nonzero and different from ±hᵢ | 4 |
| 3 | hⱼ = ±hᵢ | 2 |
| 2 | hⱼ = 0 | 2 |

When a=1 subtract a most frequent value among the p−c coefficients **outside C** from every slot. All off-C coefficients are then divisible by 2 in the integer ring of F. Indeed Y ≡ Aᵢ Aⱼ modulo 2 by Section 1 of the original proof, and the latter product uses only C. Comparing integral expansions of (Y−Aᵢ Aⱼ)/2 shows that the off-C coefficients agree modulo 2 before translation. After translation the main coefficients agree modulo 2 with those of Aᵢ Aⱼ. For a>1 this conclusion holds directly without translation.

Each nonzero main slot is occupied. In cases 4 and 3 its prescribed coefficient is a root of unity. In case 2 it is Aⱼ times a root of unity, and Aⱼ/2 cannot be integral since all its conjugates have absolute value strictly below one and it is nonzero.

## 2. A bound of thirteen slots

For a=1 use the [mean-square notation and variance identity](lift.md#3-why-so-few-coefficients-can-occur). Put W=(p−1)T, k=p−c and let x count the nonzero off-C coefficients. Among k off-C slots at least kx/2 unordered pairs differ by maximality of the chosen multiplicity. Each such difference costs at least four in W. Thus x ≤ W/(2k) < 23 by the upper bounds below. In particular the most frequent value is unique and normalization respects conjugation.

In fact x+c ≤ 13. Otherwise compare zero and nonzero off-C slots, giving W ≥ 4x(k−x). This expression increases up to k/2, so substitute x=14−c for a lower bound. For c=4,2 one can add ck because every main and off-C pair differs modulo 2. The upper bounds use the same C(t) estimates as in the [317 argument](lift317.md), allowing the weaker bound 38(p−1)+24 when c=3.

| c | Lower bound if x+c ≥ 14 | Upper bound |
|---|---:|---:|
| 4 | 40(p−14)+4(p−4) | 36p−8 |
| 3 | 44(p−14) | 38p−14 |
| 2 | 48(p−14)+2(p−2) | 42p−26 |

Each lower bound exceeds its upper bound for p ≥ 101. Hence Y has at most 13 occupied slots. At most 13×14/2+9 = 100 residue groups occur in the difference Y²−dᵢdⱼ, counting unordered pairs on the left. As 100<p, the single possible constant ambiguity in the coefficients is zero. Every group cancels separately.

For a>1 the groups cancel separately from the outset by the basis property. No bound on their number is needed to get this conclusion.

## 3. The constant group

In both cases the contribution to residue zero from Y² is Σ y_s conjugate(y_s), since opposite terms y_s ξ^s are conjugates. Take the mean over embeddings of F. On the right the constant group is 36 in case 4. In case 3 it is 36 plus a root of unity and its conjugate. In case 2 it is 6dⱼ with mean at most 42. Thus Σ M(y_s) is at most 36, 38, 42 respectively.

Let r count the nonzero occupied slots up to sign. Each nonzero main slot costs at least one, each extra pair at least eight, and an off-C nonzero central coefficient at least four. In case 4, six pairs already cost 4+4×8 = 36. In case 3, six would cost at least 2+5×8 = 42. In case 2, six cost at least 2+5×8 = 42. Thus r ≤ 6 and for r=6 neither the central coefficient nor a main direction at zero can occur.

## 4. Reduce to path configurations

Use the [weight equations of the original proof](lift.md#4-replace-the-residues-by-integer-exponents), with the r occupied pairs and their main slots. Allow zero whenever r<6. For r=6 represent constant terms by a slot and its negative.

The matrix must have full column rank over the rationals. Otherwise take a nonzero integral solution. The [Laurent identity](lift.md#5-a-square-identity-that-cannot-hold) gives a contradiction if either main exponent is nonzero, interchanging i and j if necessary. If both are zero, H(X)² and hence H(X) must be constant. But any nonzero weight occurring among the occupied slots gives a nonempty sum of terms y_s ξ^s as its coefficient. Such a sum cannot vanish. In the basis case these slots are independent. In the first-power case fewer than p slots are present and any proper subset is independent. This contradicts nonzero weights.

Choose r independent rows. The determinant is divisible by p since the actual slot representatives give a nonzero modular solution. At r=6 it is even as well. As in the 317 proof, rows of squared length above six can only be of type ±3eᵢ ± eⱼ, with squared length ten. Indeed 3eᵢ alone is impossible modulo p. In ranks up to four the determinant bound is 100, so r is five or six.

If there are k long rows, Hadamard gives

    10^k 6^(r−k) ≥ p² for r=5,   ≥ 4p² for r=6.

The arrows i → j of long rows give disjoint paths because p exceeds every prime divisor of 3ᵇ±1 for b from one through six. There are at most r−1 arrows, hence for r=5 we have p² ≤ 60,000 and for r=6 we have 4p² ≤ 600,000. Checking primes up through 389 suffices.

## 5. Reproduce the finite check

Run `node dominoes/directions.js`. The [program](directions.js) examines each p and r with k set to the **least** allowed number of arrows. If more arrows exist we can forget the excess. A direction is a pair {x,−x}, represented by the smaller positive residue.

1. Enumerate partitions of r into r−k path lengths in vertices, counting isolated vertices as paths. Order them longest first. A common nonzero scaling makes the first starting direction 1. The remaining paths start in every unused direction and proceed by multiplying by three up to sign. Sort starts for equal lengths among the remaining paths. These operations preserve the constraints being tested.
2. For each set, count representations of a nonzero residue as an unordered sum of two occupied slots. By symmetry the two signs have equal counts. Add one count at 2x for every direction and one each at x+y and x−y for each distinct pair of directions, always reducing up to sign. When r=5 try both possibilities for occupation of zero, adding one at x if zero is occupied.
3. A residue with exactly one representation has nonzero square coefficient, since this contribution is a square or twice a nonzero product. Such residues must all belong, up to sign, to {2A,2B,A+B,A−B}. Try every choice of A,B from the directions, allowing equality and one zero. This can only enlarge the possibilities because signed swaps do not change that set.
4. For every configuration passing this test there is a nonzero multiplier m putting all the directions, as centered residues, strictly inside (−p/4,p/4). These new integer coordinates give a nonzero solution to the weight equations. Indeed two sums agreeing modulo p differ by less than p in absolute value, so they agree as integers. This contradicts full rank. The checker aborts for any configuration lacking such a multiplier.

| Prime interval | Path assignments tested | Assignments reaching the multiplier test |
|---|---:|---:|
| 101–107 | 6,681,149 | 273 |
| 109–127 | 1,161,045 | 60 |
| 131–389 | 4,427,629 | 90 |

Every assignment reaching the multiplier test was excluded. The counts allow duplication. All calculations are on small integers. The proof depends on the completeness of the path enumeration and the reductions above and needs independent review.
