# From Fibonacci to Lucas sequences

**[New standalone argument for both odd residue classes of C](../fibonacci/unrestricted.pdf)** · [Checks and status](../fibonacci/README.md). For coprime odd integers $P,C$ with $P>0$ and $P^2+4C>0$, the proposed proof covers all indices from 13 onward. The earlier draft below records a different approach.

[Read the draft (PDF)](lucas.pdf) · [Markdown source](lucas.md) · [Fibonacci inputs](../fibonacci/README.md) · [Working notes](../README.md)

**Lean update.** [The proof at 25 and 50](../lean/conductor25.md) now connects the recurrence to both square exclusions, assuming the principal ideal property of the degree-ten ring. See [the exact statements](../lean/statements.txt) for the hypotheses.

**28 December 2026 · Proposed proof awaiting independent review.** Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex also assisted with this extension. No claim of priority is made.

**Revision after [the adversarial audit](audit/audit.md).** Section 4 now includes the character of the extra factor 2 and makes the parity of the test parameter explicit. Section 7 limits the higher-power substitution to odd C. For even C congruent to 2 modulo 4 the audit proposes a separate proof at the full conductor. The original main claim uses odd C throughout. [Selected Lean checks](../lean/README.md) cover the local argument and the reason for the restriction.

## Change the rule, keep the question

Start with 0 and 1. Multiply the last term by P and the one before it by C, then add. With P = C = 1 this gives Fibonacci numbers. The companion sequence uses the same rule and starts with 2 and P. When P = C = 1 it gives the ordinary Lucas numbers.

| Rule | First terms, starting at index 0 | Term at index 5 |
| --- | --- | --- |
| Fibonacci | 0, 1, 1, 2, 3, **5** | A new prime, 5 |
| Three times the last plus the preceding term | 0, 1, 3, 10, 33, **109** | A new prime, 109 |
| Five times the last minus three times the preceding term | 0, 1, 5, 22, 95, **409** | A new prime, 409 |

The question is whether some prime appears for the first time with an odd exponent. For example 17 occurs once in 34. A first appearance as a square would not suffice.

## Proposed scope

For coprime integers P and C with P positive and odd, C congruent to 1 modulo 4, and P² + 4C positive, the draft proposes a new prime of odd multiplicity at **every index from 13 onward**. Under the convention with a minus sign in the recurrence, the second parameter Q equals −C. Above 2 only indices 6 and 12 can fail, with an exact test for each in Section 1. This does not cover all Lucas sequences.

The companion sequence has the analogous threshold 7 because its nth term divides the term at 2n in the first sequence. Section 8 explains why the prime transfers. For ordinary Lucas numbers, the proposed list of all square products on distinct positive indices fits in four rows.

| Selected indices | Factors | Square |
| --- | --- | ---: |
| Empty | Empty product | 1 |
| 1 | 1 | 1 |
| 3 | 4 | 4 |
| 1 and 3 | 1 × 4 | 4 |

## What needs scrutiny

1. Sections 2–4 compare Jacobi symbols at two parameter choices. Check the powers of two in the trace at multiples of three and the cancellations when an index has several prime factors.
2. Section 5 uses the projective identities from the Fibonacci draft and a point count on an elliptic curve. The earlier draft still needs independent mathematical review.
3. **Section 7 can be reviewed separately.** It treats 25 for odd positive P and C not divisible by 4, retaining coprimality and positive discriminant. For odd C it extends to every higher power of 5. Check the passage from a norm to an ideal square, the unit signatures, and the obstruction modulo four. The finite arithmetic uses exact integers.
4. A historical comparison for this particular parameter range is still needed. See also the earlier [density argument](../../dominoes/lucas-density.md), which has different hypotheses and quantifiers.

## Reproduce the checks

Python 3.10 or newer with assertions enabled is sufficient. Each program uses the standard library. Run the commands below from this directory.

| Command | What it checks | Output |
| --- | --- | --- |
| `python3 direct.py` | Repeated gcd and square testing on 1,701,770 terms from 9,835 sequences | [Log](direct.txt) |
| `python3 characters.py` | 866,500 local sign comparisons | [Log](characters.txt) |
| `python3 products.py` | 2,899 combined tests and all subsets of the first 16 positive-index ordinary Lucas numbers | [Log](products.txt) |
| `python3 field25.py` | Norms, discriminant, prime ideal list, unit signs and square-root tests modulo four | [Log](field25.txt) |

The first three are diagnostic samples. The fourth reproduces the finite tables in Section 7. No program verifies the general proof.

To rebuild the PDF with Pandoc and XeLaTeX, run the following.

~~~sh
pandoc -s -f markdown+tex_math_single_backslash lucas.md -o lucas.tex
xelatex -halt-on-error lucas.tex
xelatex -halt-on-error lucas.tex
~~~
