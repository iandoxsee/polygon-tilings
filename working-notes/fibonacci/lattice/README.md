# A lattice proof of the Lucas sign identity

**[Six-page draft](comparison.pdf)** · [Text](comparison.md) · [Exact checks](verify.py) · [Output](check.txt) · [Formal implication](../../lean/FirstPrimes/LatticeBridge.lean)

This is a proposed written proof for independent review. It addresses the sign identity in [the unrestricted Lean theorem](../../lean/comparison.md) using ordinary one-dimensional Gauss sums. The original manuscript uses Hilbert reciprocity. Both routes aim at exactly the same Jacobi-symbol identity.

![A calculation at Fibonacci index 30 where the conjugate reverses the answer](illustration.svg)

## What makes the argument work?

A square test on a possibly very large integer can be compared with signs of real numbers. Start with a symmetric matrix built from a linear expression in a root of unity. Its determinant measures the size of a finite quotient. The sum associated with this matrix can be evaluated in two ways.

* In the finite quotient, multiplying by a unit changes the sum by a Jacobi symbol. This is where square detection enters.
* On the real side, the sum depends on the number of positive and negative directions and a second finite sum that only sees the matrix modulo four. Compare with a carefully chosen reference matrix to cancel that second sum.

The result is the parity of a concrete sum of floors. When a second unit is needed, it is a conjugate of the first. The two have the same value in the reference quotient, making their product a square there. At the real places they leave precisely the interval required by the Lucas proof.

## The completed formal proof

The [proof guide](../../lean/proof.md) explains how Lean proves the norm, action of the trace in the quotient, local symbol and global comparison using integer matrices. The resulting [unconditional theorem](../../lean/FirstPrimes/Unrestricted.lean) has no Gauss-sum hypothesis. The table below describes only the alternative proof in this note.

## What Lean checks for the Gauss-sum approach

| Part | Verified statements | Still needed for a complete construction |
|---|---|---|
| Norm | [NormLayer](../../lean/FirstPrimes/NormLayer.lean) proves the full divisor identity. [CycloProduct](../../lean/FirstPrimes/CycloProduct.lean) shows the product over **all** primitive roots is the square of the actual Lucas factor. | Identify the positive half-product with the determinant on the real order. |
| Quotient | [TraceQuotient](../../lean/FirstPrimes/TraceQuotient.lean) checks the primitive linear coefficients, cyclic quotient under the indicated algebra and size hypotheses, trace evaluation, conjugate square and congruence modulo four. | Instantiate the monogenic order, its unit, automorphism and the dual lattice with their actual indices. |
| Local symbols | [OddGauss](../../lean/FirstPrimes/OddGauss.lean) proves the Jacobi multiplier and nonvanishing for primitive cyclic characters of every odd modulus, including repeated prime factors. | Transport the discriminant pairing to those characters with the required coprimality. |
| Global comparison | [OddIndex](../../lean/FirstPrimes/OddIndex.lean) proves finite cancellation and integral orthogonalization with explicit inputs. [PhaseComparison](../../lean/FirstPrimes/PhaseComparison.lean) and [LatticeBridge](../../lean/FirstPrimes/LatticeBridge.lean) prove the phase cancellation and interval recovery, then invoke the original target. | Prove the lattice evaluation, including its rank-one normalization, and construct the four phase evaluations for these specific forms. |

The checked chain on this alternative route is `LatticeInput → Reciprocity → Target`. The first premise specifies four Gauss sums with compatible phases and normalizations. It remains substantial. The separate algebra and lattice lemmas are supporting results, and Lean does not yet use them to construct this premise. Read the [types](../../lean/statements.txt) alongside the [axiom audit](../../lean/axioms.txt) and [kernel replay](../../lean/replay.txt).

## Reproduction and pressure tests

Run `python3 verify.py` here with Python 3.10 or later and SymPy 1.14. The program uses integer matrices and exact polynomial remainders. It does not approximate complex sums or eigenvalues. It checks the worked example, 648 Lucas comparisons and 352 additional linear-form comparisons. In 104 Lucas cases removing the conjugate gives the wrong answer. The direct lattice tests include even forms, negative determinants and noncyclic discriminant groups. The categories in the log overlap.

For review, check the odd-index normalization in §3, the pairing coefficient in §4, and the reindexing by the inverse automorphism in §5. The four-row table in §6 extends the comparison beyond Lucas coefficients. We have not established its novelty.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, formalization, testing and writing.
