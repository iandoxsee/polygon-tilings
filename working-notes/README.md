# Working notes

Early results from the [polygon tilings project](../README.md). Each update records what we can prove or test so far, including corrections and questions that still need review. Ian Doxsee used **Astra 6.3** extensively for mathematical exploration, proofs, code, checks and writing.

## 28 December 2026 · From Fibonacci to Lucas sequences

**[Read the two-parameter extension](lucas/README.md)** · [Nine-page draft](lucas/lucas.pdf) · [Direct tests](lucas/direct.txt)

The proposed threshold of 13 extends to a family with two variable coefficients. The draft also predicts that the only positive indices usable in square products of distinct ordinary Lucas numbers are 1 and 3. Section 7 treats powers of five separately, using a degree-ten number field. The broader proof relies on the Fibonacci draft and awaits independent review.

## 28 December 2026 · First appearances of primes

Why did a tiling project end up studying prime numbers? A [question about counting domino tilings](../README.md#10-domino-counting-formulas) led us to ask when different expressions containing square roots can coincide. For positive integers, the product of two square roots is rational exactly when the product of the integers is a square. That makes a prime appearing an odd number of times useful evidence.

The Pell investigation led us to try the same question for Fibonacci numbers. In either sequence, look for a prime that divides a term for the first time and occurs there to an **odd** power. If we multiply that term by any collection of earlier terms, none of them can supply another copy of that prime. The product cannot be a square.

![Fibonacci term 9 is 34, with one copy of the new prime 17. Pell term 7 is 169, with two copies of the new prime 13. Only the first leaves an unpaired prime.](first-appearances.svg)

### Two proposed classifications

| Sequence | Indices above 2 lacking such a prime | Direct checks through | Draft and evidence |
| --- | --- | ---: | --- |
| Fibonacci | 6 and 12 | 131,072 | [Paper](fibonacci/Fibonacci.pdf) · [Guide and audits](fibonacci/README.md) · [Log](fibonacci/checks.txt) |
| Pell | 7 and 30 | 8,192 | [Paper](pell/main.pdf) · [Guide and code](pell/README.md) · [Log](pell/checks.txt) |

We count 5 at Fibonacci index 5 as a first appearance. Under the convention that excludes primes dividing the discriminant, 5 is also an exception. Both classifications are **research drafts awaiting independent mathematical review**. The finite checks only establish results in their tested ranges.

### What this predicts about square products

Choose any subset of the positive indices, without repeating an index. Each row lists the proposed building blocks. Take the union of any selection of blocks in that row, including the empty selection.

| Sequence | Blocks of indices | Number of square products counted by index set |
| --- | --- | --- |
| Fibonacci | {1}, {2}, {3, 6}, {12} | 16 once the first 12 terms are included |
| Pell | {1}, {7}, {2, 3, 5, 6, 10, 15, 30} | 8 once the first 30 terms are included |

For example, the third Fibonacci block works because the third and sixth terms multiply to 2 × 8 = 16. The claim requiring proof is that **every** finite square product arises this way.

### What changed and what to check

- **Fibonacci.** Parts VI and VII compare adjacent powers of three and address the remaining mixed multiples of nine. The [first audit](fibonacci/audit/review.md) records a false congruence in an earlier draft and its repair in Part IV. The [second audit](fibonacci/audit/global-audit.md) examines the path and modular argument. The [background supplement](fibonacci/PS.pdf) contains the shared mathematical tools.
- **Pell.** This draft extends the [standalone project on primitive Pell squares](https://github.com/iandoxsee/primitive-pell-squares). It also treats the possibility that an old prime times a square survives. Proposition 3 is the key comparison. The [reading guide](pell/README.md) distinguishes the finite computations used in the proof from additional checks.
- **Shared question for reviewers.** Both arguments use a modular function whose series coefficients would have contradictory denominator properties. A specialist review of this step would help assess both claims. The AI-assisted audits are internal checks.

[Back to polygon tilings](../README.md)
