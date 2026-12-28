# Does the statement capture the Lucas question?

[Four-page audit](audit.pdf) · [Source](audit.md) · [Paper](../unrestricted.pdf) · [Lean target](../../lean/FirstPrimes/LucasTarget.lean) · [Exact declarations](../../lean/statements.txt)

**The target matches the strict convention in [Granville, §1 and §7](https://arxiv.org/abs/1212.6306).** A prime must appear for the first time at this index, avoid the discriminant and occur to an odd exponent. The conjectured bound 13 applies to every index factorization for coprime odd coefficients and positive discriminant. Other coefficient classes are separate questions. The paper offers a proof for review. Lean now proves [the target and its equivalent formulations](../../lean/FirstPrimes/Unrestricted.lean).

![At index 14, the earlier factor 12013 drops out, 13 occurs twice and 421 occurs once](target.svg)

## What to inspect

| Question | Lean entry point |
|---|---|
| Are we excluding each earlier positive term and the discriminant? | [PrimitiveAt and OddAt](../../lean/FirstPrimes/Transfer.lean), [Admissible and Target](../../lean/FirstPrimes/LucasTarget.lean) |
| Does the question survive a change of recurrence convention, sign of the first coefficient, and replacement of prime witnesses by a nonsquare test? | [equivalent](../../lean/FirstPrimes/TargetEquivalence.lean) |
| Can one check just the maximal proper divisors of the index? | [maximal_iff](../../lean/FirstPrimes/LucasTarget.lean) |
| Does the square-class argument work in both directions? | [last_iff, cyclotomic_iff and outside_iff](../../lean/FirstPrimes/TargetFactors.lean), conditional on the explicit [divisor product](../../lean/FirstPrimes/CycloOrder.lean) and stated arithmetic hypotheses |
| Would a misstatement affect real examples? | [Negative and positive controls](../../lean/FirstPrimes/TargetControls.lean) |
| Is the formal sign test the one in the paper? | [SignLaw and its restrictions](../../lean/FirstPrimes/SignAudit.lean), [prime levels above five](../../lean/FirstPrimes/PrimeSignAudit.lean) |
| Which small-index calculations are separate? | [EarlyResidue](../../lean/FirstPrimes/EarlyResidue.lean) verifies the expressions modulo eight. [SmallFactors](../../lean/FirstPrimes/SmallFactors.lean) identifies the factors at 16, 20 and 24. |

The [Lean instructions](../../lean/README.md#reproduce) explain how to reproduce the checks. [statements.txt](../../lean/statements.txt) prints the key definitions and theorem types. An equivalence can hold even if both sides are false. The controls and arithmetic experiments are additional checks independent of that logical implication.

## Replay the arithmetic tests

Use Python 3.10 or later from this directory, with assertions enabled. Both scripts use only the standard library. The second imports utilities from the first.

```sh
python3 target.py > /tmp/lucas-target.txt
diff -u target-log.txt /tmp/lucas-target.txt
python3 symbol.py > /tmp/lucas-symbol.txt
diff -u symbol-log.txt /tmp/lucas-symbol.txt
```

* [Sequence checks](target.py) · [Output](target-log.txt). Odd positive first coefficient through 39, odd second coefficient from −49 through 49, coprime and positive discriminant, indices 3 through 96. This compares the entire primitive part from three calculations. Trial division checks all terms at most $10^8$ in the grid. The sparse tests use five parameter pairs and nine selected larger indices. They do not cover every index below the largest one.
* [Sign and reciprocity checks](symbol.py) · [Output](symbol-log.txt). All nonzero odd lifts and odd units for the sign table at odd levels 5 through 201. For the Jacobi comparison, eight parameter pairs, four powers of two and 31 odd parts, with all residue pairs at the smaller levels through 41 and selected pairs above. Overlapping categories in the log count comparisons, not distinct sequences. The test includes a deliberate omission of the conjugate factor to check sensitivity.

## How is the sign comparison checked?

The [direct proof](../../lean/proof.md) establishes the Jacobi identity and applies it to every allowed index. Run the [signed comparison](signed.py) with Python 3.10 or later to check negative arguments and multiple representatives of the trace. See the [output](signed-log.txt). The PDF and source in this directory record the previous audit stage.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the mathematics, formalization, tests and writing.
