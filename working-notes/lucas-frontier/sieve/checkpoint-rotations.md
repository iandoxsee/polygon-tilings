# Research checkpoint · simultaneous exponents and a returning prime

[Granville, §7](https://arxiv.org/abs/1212.6306) conjectures that for each non-periodic Lucas sequence there is a threshold beyond which **every** term has a primitive factor of odd valuation. Use his sequence hypotheses, with $c=-Q$ in our subtraction convention. Here we study coprime nonzero coefficients, nontorsion root ratio and a prime outside the discriminant first occurring at the stated index. Neither the density results nor the criteria below give this eventual conclusion for every sequence.

## Main developments

1. [Simultaneous exponents](rotation-cube.md). For each fixed coprime nondegenerate complex-root Lucas or Lehmer sequence, fixed positive multiplier $M$ and fixed $r\ge1$, at most $O(X^{r-c})$ ordered distinct prime tuples through $X$ fail at **any** $M\prod p_i^{a_i}$, $a_i\ge1$, for some $c>0$. The group calculation avoids the cancellation of opposite signs in several coordinates. A single rotated cyclotomic factor places the whole problem in a fixed number field. The [simpler shared-period proof](tower-subgroup.md) explains the one-prime sieve.
2. [Growing dimension](growing-cube.md). The proposed bound holds simultaneously over all nonempty subsets and multipliers through $(\log X)^\nu$ for $r\le\kappa\log\log X$, with a fixed power saving. The extra ingredient is a lower bound on the total length of either set of alternating gaps among the rotated roots of unity. The price is a small exponent depending on the sequence in the multiplier range. Check the uniformity in §2 and the field bookkeeping in §3 independently.
3. [A returning prime](return-quarters.md). When the largest odd prime $q$ is repeated in the index and occurs to odd valuation in the cyclotomic factor, the two quotient signs at $v$ and $qv$ are prescribed at every allowed divisor $v$. This is a coefficient-dependent obstruction for individual indices. Check the restrictions on parity, support, and lower levels. It applies in particular for all even $PQ$ with complex roots under the stated index hypotheses. It does not assume full rank of any matrix of unit signs.
4. [Certified local results](mixed-tower.md). A single contrary symbol certifies an entire prime tower. Real roots and an inert odd prime suffice. There is also a transfer rule for mixed indices using an involution on each repeated prime and three arithmetic families where this test is explicit. The CRT families have restrictions even though there is no exponent bound.

![The rotation argument in two dimensions.](rotation-cube.svg)

## Verification

The first three entries are proof drafts. Lean checks the finite sign identity, the existence of a contrary rotation in a general commutative group, and the parity projection from the stated input laws. The passage from a missing witness to these inputs and the analytic counts are on paper. The fourth entry describes the precise scope of its Lean proofs. Rebuilds and integer checks are documented in each linked file.

The earlier [squarefree draft](squarefree-complete.md) for $Q\equiv2\bmod4$, negative discriminant and squarefree $n>30$ still uses the [factor of three](triple.md). A second reading confirmed that an apparent order-$2^b h$ exception in a triple quotient would have to occur in characteristic three, already covered by the separate argument there. The abstract [two-direction question](dual.md) was bypassed by retaining the sign at the returning prime. No solution of the abstract system is claimed.

## Remaining obligations

* A complex-root tuple theorem still allows infinitely many exceptional prime bases. The previous [height estimate](free-prime.md) bounds exponents for fixed support. It gives no uniform threshold over the possible exceptional supports.
* For real roots the sign of the normalized term need not oscillate at all. For example $P=5,Q=4$ gives $(4^d-1)/3\equiv1\bmod4$ at every positive odd $d$. Thus the full-term sign test cannot supply the needed primes. A divisor of a term can retain information, as in the Lean examples. A proof using such divisors would need an independent supply of usable moduli with compatible exponent periods.
* The most direct next target for individual indices is to retain the whole oriented table $A$ in [the returning-prime argument](return-quarters.md), instead of just its half-set sums. For proper levels in the $Q\equiv2\bmod4$ case the reference disappears. Compare the resulting *same* $A$ at two different powers of $q$ with the explicit reference at the top. Do not allow a fresh table at each level. The cosine argument can have a half-integral starting point, so retain the actual real cutoff. Test especially $h q^2$ with a repeated prime of $h$ and $h q^e$ with $e\ge3$. A separate argument is needed for the no-return branch.
* In the smaller coefficient family the [four-slope result](crossings.md) already treats the no-return branch under its own stronger support hypotheses. Its top comparisons alone admit counterexamples when the returning bit is present. Earlier status and sources are in [the previous checkpoint](checkpoint-blocks.md).

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with these drafts, proofs and checks. No priority claim is made.
