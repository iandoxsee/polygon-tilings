# New prime divisors of odd multiplicity in the Fibonacci sequence

**Ian Doxsee · Research draft · Extensive use of Astra 6.3**

## Start here for the unrestricted argument

**[Standalone draft for independent review](unrestricted.pdf)** · [Source](unrestricted.md) · [Exact checks](unrestricted.py) · [Output](unrestricted-checks.txt) · [Lean proof](../lean/README.md)

[**Standalone Lean project and reproducibility instructions**](release/README.md) · [Literature comparison and review questions](release/REVIEW.md)

## The complete proof in Lean

**[Guide to the argument](../lean/proof.md)** · [Final theorem](../lean/FirstPrimes/Unrestricted.lean) · [Scope check](../lean/CheckScope.lean) · [Kernel replay](../lean/replay.txt) · [Axioms](../lean/axioms.txt)

For coprime odd integers $P,Q$ with $P^2>4Q$, let $W_0=0$, $W_1=1$ and $W_{n+2}=P W_{n+1}-Q W_n$. At every $n\ge 13$, some prime first appears at $n$, avoids the discriminant and has odd exponent in $W_n$. The proof allows either sign of $P$ and every factorization of $n$. For Fibonacci numbers it also classifies all finite sets of distinct positive indices with square product.

The final theorem `FirstPrimes.Unrestricted.target` has type `FirstPrimes.LucasTarget.Target`. The [matrix reciprocity proof](../lean/FirstPrimes/IntegralQR.lean) establishes the [Jacobi identity](../lean/comparison.md) needed to reach this result. The [Gauss-sum paper](lattice/README.md) describes a separate route. Older PDFs record earlier stages of the work.

![The conjugate changes the answer at Fibonacci index 30](lattice/illustration.svg)

### Does the theorem say exactly what we mean?

**[Four-page audit](target-audit/audit.pdf)** · [Reproducible tests](target-audit/README.md) · [Formal target](../lean/FirstPrimes/LucasTarget.lean) · [Equivalent minus-sign formulation](../lean/FirstPrimes/TargetEquivalence.lean)

A single prime must pass all three tests. In this example 13 and 421 both appear for the first time and avoid the discriminant, but only 421 has odd multiplicity. The equivalence with the nonsquare test is formalized. The theorem now has an end-to-end Lean proof.

![The primitive part of term 14 is 13 squared times 421](target-audit/target.svg)

### A finite proof for both reduced sign laws

**[Four-page explanation](auxiliary.pdf)** · [Source](auxiliary.md) · [Lean proof map](../lean/README.md#a-finite-contradiction-for-both-reduced-branches) · [Final theorems](../lean/FirstPrimes/NoReducedSigns.lean) · [Checks](auxiliary.py) · [Output](auxiliary-log.txt)

A hypothetical failure would force a certain number to be divisible by 16 for **every** allowed fraction. Fix the numerator at 13 and double the denominator. The top row shows the period for level 105, the bottom row the difference of the periods for 45 and 15. A remainder of 8 in either column already rules out the required pattern for that row.

![At numerator 13 the adjoined period has remainders 8 and 0, the paired difference has 0 and 8](auxiliary.svg)

The numerator 13 is just an example. Section 7 proves that some fraction must work for every required level. Lean checks the contradiction from the reduced sign tests in both branches. The [new assembly](../lean/comparison.md) proves the derivation and the other index cases assuming the explicit Jacobi comparison in §2. Run `python3 auxiliary.py` to compare the four displayed numbers by direct summation and reciprocity, check 15,912 denominator pairs and test the projection on eight prime powers.

### From interval signs to path cancellation

**[Four-page guide](finite-laws.pdf)** · [Source](finite-laws.md) · [Lean proof map](../lean/README.md#from-interval-signs-to-equation-8) · [Endpoint theorems](../lean/FirstPrimes/SignPeriod.lean)

The four sums below have an even number of odd halves. An elementary identity explains why this always works at the levels used in the proof. Lean now connects the required sign tests from (1) to both versions of (11), including construction of the path and the proof of (10). The sign tests and level conditions are inputs. The unrestricted theorem remains open to verification.

![At level 21 the two odd halves 63 and minus 63 cancel modulo two](finite-laws.svg)

[Exact checks](finite-laws.py) · [Output](finite-laws-log.txt). Run `python3 finite-laws.py` with Python 3.10 or newer and assertions enabled. The script checks every residue pair at odd levels through 75 and tests the floor comparison with both positive and negative lifts.

**[Proof of (10)](../lean/FirstPrimes/PathTen.lean)** · [From signs to (11)](../lean/FirstPrimes/SignPeriod.lean) · [The two contradictions in Lean](../lean/FirstPrimes/PeriodExamples.lean)

The sign tests would force the period to be divisible by 16. Lean proves that both examples below leave remainder 8, using Euclidean division and reciprocity. The Python script checks the same values by direct summation. At 105 this rules out both proposed sign laws for the original level 35. At 45 it rules out invariance at 45. A proof for all levels still needs the uniform contradiction in Section 7.

![The two computed periods lie halfway between successive multiples of 16](finite-laws-periods.svg)

| Level | Endpoint | Edges | Computed period | Modulo 16, computed / forced by (11) |
|---:|---:|---:|---:|---:|
| 105 | 211/1680 | 42 | 58,632 | **8** / 0 |
| 45 | 271/630 | 20 | −648 | **8** / 0 |

### Two shorter arguments

**[Moving a prime by pairing divisors](factor-move.pdf)** · [Source](factor-move.md) · [Lean theorems](../lean/FirstPrimes/LeafParity.lean)

The draft moves a prime factor between two coordinates without changing a parity. The direct proof pairs the terms indexed by $z$ and $pz$. Lean now checks that move and both factor-of-three transfers on the arithmetic sums. [Read what is still assumed](../lean/README.md#from-the-recurrence-to-the-local-sums).

![At level 105 a factor of five moves between coordinates](factor-move.svg)

**[The weighted path identity by finite differences](finite-path.pdf)** · [Source](finite-path.md) · [Exact tests](finite-path.py) · [Output](finite-path-log.txt) · [Lean proof of (10)](../lean/FirstPrimes/PathTen.lean)

The second derivation of (10) sums a cubic difference on a finite grid. Adjacent edges cancel the intermediate Dedekind sums. The formula gives an endpoint correction even when the level does not divide the last denominator. For the paths in (9), the difference after accounting for the path sums is a multiple of the Jordan totient, hence divisible by 64. The separate parity information in (8) still gives the final modulus 16 in (11).

![Interior endpoint values occur with opposite signs](finite-path.svg)

Run `python3 finite-path.py` with Python 3.10 or newer and assertions enabled. The exact tests are separate from the original script.

### Status of the main draft

**[Adversarial review and corrections](adversarial/README.md)** · [Replay log](adversarial/audit-log.txt). The revised paper requires a positive interval multiplier in §2 and separates even factors before identifying the first odd degree in §7. The theorem statement is unchanged. The formalization now includes the signed factor move, the exceptional character contradiction, the vanishing deductions and the corrected coefficient argument, each with explicit hypotheses.

The formal theorem gives a prime that occurs for the first time, outside the discriminant, to an odd exponent at **every index from 13 onward**. The index can have any number of prime factors, of any size and multiplicity. This covers Fibonacci and the Lucas recurrence $U_{j+2}=P U_{j+1}+C U_j$ starting at 0 and 1 for coprime odd integers $P,C$ with $P>0$ and $P^2+4C>0$. Granville's conjecture for all nonperiodic Lucas sequences is broader.

For Fibonacci, allowing the prime 5 at index 5 leaves exactly 6 and 12 as exceptions above index 2. A square needs an even number of copies of every prime. At the largest remaining index a new prime of odd multiplicity cannot be paired off by earlier terms. Thus the theorem gives exactly sixteen finite sets of distinct positive indices with square product, including the empty set. Section 1 gives the short argument.

![The odd part 35 uses level 105 and the odd part 45 uses levels 45 and 15](unrestricted.svg)

**How the argument works.** A hypothetical failure would force a rigid pattern in the parity of a sum of floors. Introducing a factor of 3 when needed makes the different cases obey one cancellation rule. The path calculation then forces divisibility by 16. Comparing two denominators gives a parity relation, and finite differences isolate a single term that cannot cancel.

**What to review first.** Check the possible old prime in §2, the change of modulus and signs in (6)–(7), and the weights and divisibility in (9)–(11). Section 7 gives the finite contradiction. Appendix A retains an alternative proof using the bounded-denominator theorem for modular functions on congruence subgroups. This draft supplies its own arguments in place of the dependencies on earlier project drafts. It has no end-to-end Lean verification or independent peer review.

Run `python3 unrestricted.py` here with Python 3.10 or later and compare the output to the log. The script checks selected finite identities and paths, then evaluates explicit matrices for ten levels. The two examples at the end of §7 come from this list. The computations alone cannot establish the general theorem.

## Earlier Fibonacci manuscript

[Read the paper](Fibonacci.pdf) · [Mathematical background](PS.pdf) · [Source](Fibonacci.md) · [Run log](checks.txt)

The proposed classification leaves only 6 and 12 among positive indices above 2 without a prime appearing for the first time to odd multiplicity. If the prime must avoid the discriminant 5, also exclude 5. A different result in the same paper concerns nonsquare cyclotomic factors at every positive odd recurrence coefficient. Only the ordinary Fibonacci case has the full first-appearance statement here.

## First read the three-page proof

**[Sixteen ways to make a square](smooth.pdf)** · [Text](smooth.md) · [Lean theorem](../lean/FirstPrimes/FibSmooth.lean) · [Build and audit](../lean/README.md)

Take Fibonacci numbers at indices whose only possible prime factors are 2, 3 and 5. No matter how high the exponents go, there are exactly sixteen finite selections giving a square product, counting the empty selection. The blocks in the picture give every one. For example, picking indices 3, 6 and 12 gives $2\cdot8\cdot144=48^2$.

![Four blocks of indices. Take either, both or neither of 1 and 2, include 3 and 6 together or omit both, and optionally include 12.](blocks.svg)

Lean checks the entire statement on this family. At every such index above 2 the strict primitive prime condition holds except at 5, 6 and 12. The prime 5 at index 5 is new but divides the discriminant. The proof covers both the newness of the other primes and the parity of their exponents. It also proves a transfer to sampled recurrences. The general Fibonacci theorem in the longer paper remains a proposal.

## Can we allow any number of prime factors?

**[Short route for high powers](powers.pdf)** · [Proposed unrestricted reduction](bridge.pdf) · [What Lean proves](../lean/README.md)

Write the index as a product of prime powers. Raising an exponent and introducing a new prime have very different effects. The new calculation handles any chosen set of primes as soon as one exponent exceeds its own threshold. It works even with arbitrarily many factors of three. The separate reduction treats every remaining combination by invoking deeper parts of the longer draft.

![Three routes with their hypotheses and remaining dependencies](scope.svg)

### One high exponent suffices

For each prime $p\ge5$ in the index, test the other distinct primes $r\ge5$. If $p$ has exponent $e\ge2$ and none of the numbers $r^{p-1}-1$ is divisible by $p^e$, the floor-sum obstruction works. For the largest prime $p\ge5$, the simple bound $e\ge(p-1)/2$ guarantees success for every choice of smaller primes and exponents. Given a fixed set of primes, only finitely many odd parts need another method. The arithmetic conclusion requires the [reciprocity argument](../reciprocity/signs.md).

![With primes 83 and 4871, reaching exponent three on either prime suffices. Four positive exponent pairs remain for another method.](box.svg)

[Proof](powers.md) · [Python checks](powers.py) · [Results](powers.txt)

### Removing the numerical cutoff in the largest-prime argument

The [odd-order proof](faithful.md) gives three criteria on $q\equiv3\bmod4$. The [even-order argument](even-group.md) includes certain $q\equiv5\bmod8$. In these cases every subset of smaller primes above 3 is allowed. Any powers of those primes and 2 are permitted, with at most one factor of 3. Examples beyond the earlier limit are $q=1\,000\,589$ and $q=241\,498\,268\,327$. There is no assertion that the criteria cover every prime. [Checker](faithful.py) · [Results](faithful.txt)

### The unrestricted question

[From a single interval to unrestricted prime support](bridge.md) and [its finite identities](first-principles.md) connect the original sign condition directly to the two global contradictions. The argument handles the two branches with and without a factor of nine. A single factor of three reduces away, and the prime and small-support arguments remain separate. The [five-page PDF](bridge.pdf) combines these notes. The path identities, modular arguments and reciprocity step need independent review.

Run the checks with Python 3.10 or later. The [interval checker](bridge.py) tests [52,384 arguments](bridge.txt). The [companion](first-principles.py) tests [82,752 primitive pairs](first-principles.txt). These calculations check the finite formulas only. The entire project used Astra 6.3 extensively, with ChatGPT and Codex assistance on mathematics, code, formalization and writing.


## Shorter routes through the general argument

These depend on the [reciprocity implication](../reciprocity/signs.md) for two odd coprime coefficients and positive discriminant. The elementary prime witnesses and an abstract cancellation step have now been formalized. The reciprocity step has not.

1. [Two elementary prime witnesses](prime-floor.md) exclude both possible patterns at every prime above five. Three floor identities remove repeated primes above three and one factor of three. [Code](primecheck.py) · [Output](primecheck.txt)
2. [Projecting the parity obstruction](projection.md) handles safe largest primes with at most one factor of three. At $3^b s$, $b\ge2$ and $(s,6)=1$, it handles all cases with no $p\mid s$ congruent to $\pm1$ modulo $3^b$. For example it works at $9\cdot5\cdot7$ and is silent at $9\cdot17$. [Code](projection.py) · [Output](projection.txt)
3. [Checking many composite indices at one prime](largest.md) explains how to handle products with at most three distinct primes above 3 whose largest is between 7 and a million, allowing unlimited exponents, any power of two and at most one factor of three. When the largest prime is 3 modulo 4 the same calculation allows any number of smaller primes. [C++](largest.cpp) · [Run](largest.txt) · [Independent Python replay](verify.py) · [Run](verify.txt)

![The projection works at 78,492 primes. Three primes require 96 direct checks, all of which pass.](routes.svg)

## What survives a change of coefficients?

![The two searches through index 4096 with proposed negative-discriminant families below](outside.svg)

* [One even coefficient](even.md) gives partial arguments for $(P,C)=(1,4),(6,1)$ and a test excluding square trace quotients. The search strips out old primes by gcd before testing the remaining integer for squareness. [Code](evencheck.py) · [Output](evencheck.txt)
* [Negative discriminants](extension.md) proposes extensions at 40 and 48 and partial progress from 32. It depends on earlier descent and local calculations. For odd coefficients a genus-three curve remains open in the powers-of-two argument. The search bound 5,000 is a height bound on the rational coordinate. [PARI/GP code](extension.gp) · [Output](extension.txt)

Run the Python scripts with Python 3.10 or later, using the default settings. The C++ commands are in [the largest-prime note](largest.md). Run `gp -q -f extension.gp` with PARI/GP 2.17.2. These checks do not settle the general Granville problem. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance in mathematical exploration, formalization, implementation, testing and writing.

## Reading the longer manuscript

Pages 1–2 state both claims and the consequences for products. They illustrate the issue at 153, where the prime 17 occurs despite first appearing at index 9. The paper gives proposed proofs, with no claim of peer review or of historical priority. The author used Astra 6.3 extensively, with further assistance from ChatGPT and Codex. Two separate AI audits are included below.

| Pages | Argument | Question for the reader |
|---|---|---|
| 3–4 | I. Tripling obstruction | Are the path sums independent of the choice of path, including signed subdivisions? |
| 4–10 | II–III. Odd and twice-odd indices | Do the character identities survive reduction at nonunits and the loss of powers of two? |
| 10–13 | IV. Higher powers of two | Check the corrected local descent, the elementary transitivity argument and the comparison at the prime itself. |
| 13–15 | V. Inherited primes at the earlier levels | Check the balanced character on the exceptional gcd class and the low-index exceptions. |
| 15–18 | VI. Local characters for multiples of nine | Check the endpoint in the paired floor sum and the two divisor layers. |
| 19–23 | VII. All remaining multiples of nine | Check propagation using translation by three, cancellation at missing positions, the cusp argument and the comparison at a multiple of the inherited prime. |

PS reproduces the required parts of §§3–5 of the related Pell paper. The Fibonacci argument uses no computational certificate or result about Pell prime factors. The background on modular forms is the same in both papers, so a specialist check of that input would benefit both projects.

## Audit record

* [Descent, prime comparison and path checks](audit/review.md) identifies a false congruence in the predecessor to Part IV and gives the repair now in the paper. The older notes called Parts II, III, IV and V odd, twice, higher and witness, respectively. Its §5 discusses a discarded route which the current proof does not need.
* [Second review of the adjacent levels](audit/global-audit.md) checks the repeated prime in the level, the path and the analytic contradiction. The optional alternative argument for bounded denominators is separate from the proof.
* [Recorded outputs](checks.txt) include 1,600 path pairs. The 539 nonzero sums are expected, as this checks the reduction before imposing the hypothetical vanishing. The 3,640 failures of the old congruence are intentional regression tests. The corrected step passed all of them.

## Reproducing the evidence

Run `sh checks/run.sh` from this folder with Python 3.10 or newer, assertions enabled, a C++17 compiler named g++, and the GMP C++ development package. The direct test uses about 730 MiB. Run any Python file separately with just the standard library. The scripts have no network dependencies.

* `odd.py`, `even.py`, `paired.py`, `prime.py` and `paths.py` check arithmetic, symbolic reductions and path identities.
* `inherited.py` finds the 154 primes below 10,000 with first index divisible by nine by iterating the recurrence. It checks 924 zero identities and 1,848 Frobenius comparisons, including repeated prime factors.
* `direct.cpp` works with full Fibonacci integers to index 131,072. Every prime shared with an earlier term divides a term at a maximal proper divisor of the index by strong divisibility. Repeated gcd and division remove exactly these primes. An integer square test on the remaining part detects failure of the proposed property.
* `rank.py` uses characters at primes avoiding every term in the sample. Every square subset lies in the kernel of the resulting matrix. Binary elimination gives a lower bound of 8,188 on the rank for the first 8,192 terms. Four elementary relations give the matching upper bound. This calculation needs no first-appearance theorem.

The tests do not prove the unrestricted results. For a PDF rebuild, run XeLaTeX twice on [Fibonacci.tex](Fibonacci.tex) and pdfLaTeX twice on [PS.tex](PS.tex). The first TeX source can also be regenerated using `pandoc -s -f markdown+tex_math_single_backslash Fibonacci.md -o Fibonacci.tex`.
