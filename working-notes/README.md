# Working notes

## New prime divisors of Fibonacci and Lucas numbers

**[Read the standalone paper](fibonacci/unrestricted.pdf)** · [Beginner’s guide](reader-guide.md) · [Checks and review priorities](fibonacci/README.md) · [Lean proof](lean/README.md)

**[Beyond odd coefficients and real roots](lucas-frontier/README.md)** · [Uniform finiteness and effective bounds](lucas-frontier/heights.md) · [Quarter intervals in Lean](lean/FirstPrimes/QuarterObstruction.lean) · [Threshold search](lucas-frontier/threshold/README.md)

## The complete proof in Lean

**[Guide to the argument](lean/proof.md)** · [Final theorem](lean/FirstPrimes/Unrestricted.lean) · [Scope check](lean/CheckScope.lean) · [Kernel replay](lean/replay.txt) · [Axioms](lean/axioms.txt)

For coprime odd integers $P,Q$ with $P^2>4Q$, let $W_0=0$, $W_1=1$ and $W_{n+2}=P W_{n+1}-Q W_n$. At every $n\ge 13$, some prime first appears at $n$, avoids the discriminant and has odd exponent in $W_n$. The proof allows either sign of $P$ and every factorization of $n$. For Fibonacci numbers it also classifies all finite sets of distinct positive indices with square product.

The final theorem `FirstPrimes.Unrestricted.target` has type `FirstPrimes.LucasTarget.Target`. The [matrix reciprocity proof](lean/FirstPrimes/IntegralQR.lean) establishes the [Jacobi identity](lean/comparison.md) needed to reach this result. The [Gauss-sum paper](fibonacci/lattice/README.md) describes a separate route. Older PDFs record earlier stages of the work.

![The conjugate changes the answer at Fibonacci index 30](fibonacci/lattice/illustration.svg)

**[Which theorem is being proved?](fibonacci/target-audit/README.md)** · [Formal target](lean/FirstPrimes/LucasTarget.lean) · [Earlier audit of equivalent tests](fibonacci/target-audit/audit.pdf)

**[Finite contradiction at every reduced level](fibonacci/auxiliary.pdf)** · [Lean exclusions](lean/FirstPrimes/NoReducedSigns.lean) · [Example at numerator 13](fibonacci/auxiliary.svg)

[From interval signs to path cancellation](fibonacci/finite-laws.pdf) · [What Lean assumes and proves through equation (11)](lean/README.md#from-the-single-level-formula-to-the-periods) · [Worked example](fibonacci/finite-laws.svg)

[Moving a prime by pairing divisors](fibonacci/factor-move.pdf) · [Independent finite proof of the path identity](fibonacci/finite-path.pdf) · [What Lean verifies in Sections 2, 4, 5 and 6](lean/README.md#from-the-recurrence-to-the-local-sums)

[Three adversarial checks and two corrections](fibonacci/adversarial/README.md) · [New Lean results and their hypotheses](lean/README.md#local-steps-in-the-unrestricted-argument)

The theorem covers arbitrary factorizations of the index. It gives a new prime of odd multiplicity at every Fibonacci index above 2 except 6 and 12, counting the prime 5 at index 5. It also treats a family of Lucas sequences with two odd coefficients and positive discriminant. The paper is open for independent review.

![How the auxiliary factor of 3 puts the two cases into the same proof](fibonacci/unrestricted.svg)

## Earlier reductions for arbitrarily many primes

**[One large exponent suffices](fibonacci/powers.pdf)** · [Unrestricted reduction](fibonacci/bridge.pdf) · [Lean checks](lean/README.md) · [All supporting notes and code](fibonacci/README.md)

For any fixed finite set of odd primes, the new floor-sum test works outside an explicit finite set of odd parts. A separate argument removes the earlier numerical cutoff for certain largest primes. The unrestricted reduction still needs the global arguments in the Fibonacci draft. The arithmetic conclusions depend on the proposed reciprocity step.

![Three approaches to arbitrary prime support with their remaining dependencies](fibonacci/scope.svg)

## Which Fibonacci numbers multiply to a square?

**[Three-page explanation](fibonacci/smooth.pdf)** · [The Lean theorem](lean/FirstPrimes/FibSmooth.lean) · [Research extensions and checks](fibonacci/README.md)

At indices built from 2, 3 and 5 there are exactly sixteen finite selections giving a square, including the empty selection. This part has a complete Lean proof. The [largest-prime shortcut](fibonacci/largest.md) and [extensions to other recurrences](fibonacci/even.md) are working arguments for review.

![Sixteen ways to choose Fibonacci indices giving square products](fibonacci/blocks.svg)

## From Lucas sequences back to statistical mechanics

**[What can a domino count detect?](response/patterns.md)** · [Spatial fields, quantum information and diffraction](response/fields.pdf) · [Weighted recurrences for rectangles and cylinders](response/weighted.pdf) · [Comparison with prior work](response/literature.md)

**[Start with the physical model](response/README.md)** · [Recurrences and susceptibility](response/response.pdf) · [New arithmetic draft](quartic/paired.pdf) · [What Lean checks](lean/README.md)

![Distribution of vertical dominoes as the relative weight changes](response/strip.svg)

At equal weights our proposed proof gives the minimal denominator for every orientation moment sum at every width from two onward. The extension to rational weights on specific infinite families uses our Lucas work. The finite-width shift in the peak of the orientation response has a separate calculation.

The [new classification](quartic/README.md) includes all indices with totient 8, 10 or 12 when combined with the earlier drafts. Lean now reduces the entire family $2^a3^b7^c$ with $b,c>0$ to two explicit exclusions. The elliptic curve proofs of these exclusions still need independent review.

Early results from the [polygon tilings project](../README.md). Each update records what we can prove or test so far, including corrections and questions that still need review. Ian Doxsee used **Astra 6.3** extensively for mathematical exploration, proofs, code, checks and writing.

## 28 December 2026 · What happens when a new prime arrives twice?

**[Begin with a worked example, terminology and a review plan](reader-guide.md)**

A prime that appears for the first time with an odd exponent prevents a product with earlier terms from being a square. At the thirtieth Pell number the only new prime is 31, and both copies arrive together.

![Each prime factor of the thirtieth Pell number labeled by its first occurrence](pell30.svg)

| Question | Working result | Paper and checks |
|---|---|---|
| How far can exceptions persist as the sequence varies? | For a fixed finite list of index primes, only finitely many failures beyond sharp boundaries of 12, 18 and 30, depending on the parameters. No explicit threshold follows. | [Lucas and Lehmer finiteness](smooth/README.md) |
| Can we find every exception on specific families? | For real roots, five families starting at indices of totient eight have only Pell 30. All positive powers of 11, 13, 17 or 19 with arbitrary doublings have no failures. | [Main paper and addendum](quartic/README.md) |
| What changes when the second coefficient is square? | Three exceptions on nine families. A doubled-index argument handles more general coefficients at 28, 36 and their extensions. | [Two related papers](nine/README.md) |
| Can we shorten the arguments for odd coefficients? | A single reciprocity calculation, with a check through odd part ten billion. The unbounded application retains earlier dependencies. | [Sign test](reciprocity/README.md) |

These are proposed proofs for external review. [Counterexample searches](diagnostics/README.md) are listed separately from the calculations required for a proof. The [22 Lean modules](lean/README.md) cover selected steps only.

## 28 December 2026 · Formal proofs and two more Lucas families

**[Lean package and proof guide](lean/README.md)** · [Axiom report](lean/axioms.txt) · [Corrections to the first Lucas draft](lucas/audit/audit.md)

The first 16 Lean modules check selected arguments for Pell, Fibonacci and Lucas sequences. The [new proof at 25 and 50](lean/conductor25.md) connects the square tests to the recurrence factors at all higher powers for odd coefficients, conditional on the principal ideal property of a degree-ten ring. The full classifications still depend on unformalized steps. One audit finding changed the draft. If $C=2$, replacing it by $C^5=32$ loses a hypothesis needed at index 25. The [revised paper](lucas/lucas.pdf) restricts that substitution. A separate argument for even $C$ is under review.

| Recurrence coefficients | Proposed result | What to read |
| --- | --- | --- |
| Odd $P$, $C\equiv1\pmod4$ | Only 6 and 12 can fail above 2 | [Corrected draft](lucas/README.md) |
| Odd $P$, $C\equiv3\pmod4$ | Only 3, 6 and 10 can fail above 2 | [New draft and examples](lucas-three/README.md) |
| $P=2t$, $C=H^2$, $t^2+H^2=2s^2$ | An infinite subfamily has no failures above 2, including $P=14$, $C=289$ | [Pell comparison and remaining cases](lucas-even/README.md) |

Here a failure means no new prime occurs to odd multiplicity. In the first two rows $P>0$, the coefficients are coprime and $P^2+4C>0$. The last row uses positive coprime $t,H$ and also excludes primes dividing the discriminant. The [even-parameter draft](lucas-even/README.md) gives the additional congruences for its subfamily.

![Modulo 257 the eight possible residues form a cycle. All eight outputs are nonsquares.](lucas-even/cycle.svg)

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
