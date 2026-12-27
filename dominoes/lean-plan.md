# Lean formalization plan for the domino project

Planning only. No Lean project has been initialized and no lemma is claimed to compile. The first deliverable should be a small checked implication with a precise mathematical boundary.

## First milestone

**Assume the positive-identity classification of Guo and Tao, Conjecture 9, for one parameter n. Prove that the number of distinct signed product bases equals the proposed order.**

Start with a finite type of positions, one Boolean per position, an optional global sign and a map from choices to positive products. Treat the three seventh positions and five positions in the thirtieth block as disjoint named finite subsets when present. Include the shared third exactly once. State the assumed relation classification explicitly.

1. Cancel shared selections. A nonempty equality contains a minimal nonempty subidentity by finite descent. Remove it and repeat. Every deletion preserves disjointness.
2. Identify equality of absolute products with equality of the two bit maps in [the order note](orders.md#4-count-the-images), and equality of every untouched bit. The reverse implication needs the known identities.
3. Check the maps on 8 and 32 inputs. Derive the fiber multiplicities. At odd n the seventh duplicate has opposite signs. At even n an overall sign is available. Prove the count including n=2 and n=7.
4. State the result without division, for example 32R = 21M when both exceptional divisors occur. Separately prove that a sum of distinct nonzero exponentials with positive weights has minimal recurrence order R using a Vandermonde matrix.

This first theorem would certify precisely how the conjectured primitive identities imply the numerical rule. The hypothesis remains visible until the arithmetic and algebraic work is formalized.

## Dependency map and effort

These are planning estimates in focused person-weeks for a contributor comfortable with Lean 4 and mathlib. Some work can proceed concurrently. The range depends heavily on the number-field library and the speed of checking finite computations.

| Work package | Completion criterion | Estimate |
|---|---|---:|
| Finite product count | First three steps above including all sign cases | 1–3 |
| Recurrences and inheritance | Vandermonde lower bound, upper bound, multiplicative embedding and density gap | 2–4 |
| Residue lift | Abstract finite slots, rational row span, Cramer and Hadamard bounds, Laurent contradiction | 4–9 |
| Cyclotomic arithmetic | Integral expansions, conjugate averages, square classes, parity and reduction with the original cutoff 1,000 | 10–24 |
| Arithmetic classification | Norm formula, separation by valuations, exceptional identities and interval certificates | 8–20 |
| Stronger cutoffs and finite checks | Path proof at 317, direction search at 97, Pell witness replay and coverage | 6–16 |
| Tilings to the rectangle product | Formal board and tiling definitions and a proof of the rectangular enumeration formula if no reusable theorem is available | 10–30+ |

Budget the first count separately. Re-estimate after it compiles. A theorem starting from the classical product is useful in its own right. A theorem starting from actual perfect matchings of a rectangular grid also needs the last row. Reach the original 1,000 bound before tackling 317 and 97.

## Library reconnaissance

The following source links were inspected at mathlib revision edb16c160bec3b41b5417345b054a8d0cb069aec. They are leads for the eventual implementation. No compatibility test has been run.

* [Cyclotomic integers](https://github.com/leanprover-community/mathlib4/blob/edb16c160bec3b41b5417345b054a8d0cb069aec/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean) includes `adjoin_singleton_eq_top` and `integralPowerBasis` for a primitive root. We still need to derive the relative slot expansions and the unique relation in the first-power case.
* [Adjugate and Cramer](https://github.com/leanprover-community/mathlib4/blob/edb16c160bec3b41b5417345b054a8d0cb069aec/Mathlib/LinearAlgebra/Matrix/Adjugate.lean) provides matrix infrastructure for the modulus obstruction. The maximal-minor choice and norm estimates need a separate proof.
* [Laurent polynomials](https://github.com/leanprover-community/mathlib4/blob/edb16c160bec3b41b5417345b054a8d0cb069aec/Mathlib/Algebra/Polynomial/Laurent.lean) are one option. Clearing negative exponents first may make the simple-root comparison easier.
* [Euler's criterion](https://github.com/leanprover-community/mathlib4/blob/edb16c160bec3b41b5417345b054a8d0cb069aec/Mathlib/NumberTheory/LegendreSymbol/Basic.lean) offers a route to checking individual nonsquare witnesses. Verify exact statements against the pinned version when starting.

## Computational trust boundary

Separate search from checking. Let external programs propose a prime and a negative character for each required multiplier, or a short multiplier for each admissible path configuration. Prove that the checker implies the corresponding proposition. Prove coverage of the enumeration rather than trusting its count. Start with a tiny sample and measure validation time and memory before committing to millions of cases. Decide explicitly whether the final build permits native evaluation or requires kernel-checked certificates. Document that choice and inspect theorem axioms at every release.

For external mathematical review before formalization, prioritize [the original lift](lift.md), [the 317 refinement](lift317.md) and [the support test](lift97.md). A flaw there would change which finite checks are worth formalizing.
