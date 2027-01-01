# Beyond odd coefficients and real roots

In the Lucas sequence $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$, ask whether a prime **arrives for the first time** at index $n$, avoids $P^2-4Q$, and divides $U_n$ an odd number of times. Call such a prime a witness. This is the question in [Granville, §7](https://arxiv.org/abs/1212.6306) with nondegeneracy made explicit. We assume coprime nonzero integer coefficients and that the ratio of the two characteristic roots is not a root of unity.

![Example showing how the recurrence for P=1, Q=2 gives an old prime 3 and a new prime 31 at index 16.](example.svg)

An old prime can occur again. A new prime with an odd exponent cannot be cancelled by multiplying by earlier terms. This explains the link to square products. The original [Lean theorem](../lean/proof.md) gives a witness at **every** $n\ge13$ when both coefficients are odd and $P^2>4Q$. Here we investigate what survives when we leave that setting.

**Quarter signs and primitive divisors** · [Research guide](quarter-signs/README.md) · [Five ratios](quarter-signs/five-ratios.md) · [Simultaneous signs](quarter-signs/simultaneous-density.md) · [Arithmetic transfers](quarter-signs/low-turns.md)

The drafts give a common identity for several missing primes, a density-one argument for the sign tests and new index families. The [report](quarter-signs/parallel.md) separates the proposed proofs from finite checks and records the remaining cases at $Q=15$. Granville’s general question remains open.

**Two ways to use many index primes together** · [Two infinite sets](sieve/block-reflection.md) · [A graph and a rank bound](sieve/tree_extension.md) · [The boundary case](sieve/reflection-boundary.md) · [Lean output](sieve/graph-lean.txt)

Take $Q=3$ and even $P$ with $3\nmid P$ and $P^2>12$. Pick 17 and any nonempty collection of primes congruent to 3 modulo 4. At every index made from those primes with arbitrary positive exponents and any power of two, the draft gives a witness. A second proof uses the pattern of squares among the index primes. Both allow arbitrarily large primes. The graph proof excludes the required rank loss on a quotient under explicit conditions. The general half-rank question and Granville’s unrestricted conjecture remain open. Lean checks selected implications. These written arguments need independent review. Ian Doxsee used Astra 6.3 extensively in the work.

![Examples of a two-set construction and a chain of primes](sieve/block-reflection.svg)

**When several tests fail together** · [Bounds and worked example](sieve/peeling.md) · [Repeated primes](sieve/mixed-digit.md) · [Sign ranks](sieve/all-levels.md) · [Another real coefficient class](sieve/critical-quarter.md) · [Lean output](sieve/half-signature-lean.txt)

With $Q=3$ and even $P$ coprime to 3 satisfying $P^2>12$, the new draft gives a witness at every index from 13 with all prime factors at most 10,000. The index itself and its exponents are unbounded. For broader real families, [one outside prime](sieve/peeling.md#4-a-single-prime-has-to-account-for-every-repetition) must satisfy simultaneous order constraints if the sign test fails. The arithmetic needs independent review. Lean checks selected steps. Ian Doxsee used Astra 6.3 extensively in this research.

![How the prime deletion test reduces the calculation](sieve/peeling.svg)

**One quarter test across all powers of two** · [Proof draft](sieve/common-quarter.md) · [When the test cancels](sieve/dyadic-budget.md) · [Lean checks](sieve/quarter-turns-lean.txt) · [Coefficient census](census/)

For example, at $(P,Q)=(2,-7)$ the proposed progression changes from multiples of 56 to every multiple of 7 from 14 onward. An iterated quarter turn reduces the sign calculation at every higher power of two to a single odd level. A second argument can compensate for missing primes when a sufficiently high power of two divides the index. Both drafts require independent review. The Lean files verify parts of the argument. The counts of entire tails in the census are unchanged. Ian Doxsee used Astra 6.3 extensively in this work.

![Progressions with steps 56 and 7](sieve/common-quarter.svg)

**One test for every exponent of the largest prime** · [Proof draft](sieve/growing-odd.md) · [Lean divisor lemma](sieve/DivisorWindow.lean) · [Checks](sieve/audit_growing_odd.py)

At $n=2^a M q^e$ with odd squarefree $M>1$, the test uses only the sign rank at the prime $q$. Full rank and $q>4M$ suffice. For example one calculation covers all positive powers of 5003 alongside $3\cdot5\cdot7\cdot11$, with any power of two. The witness statement here assumes nonreal roots, $P$ even or $4\mid Q$, and the size condition in the draft.

![A single divisor gives an odd count](sieve/growing-odd.svg)

**Independent prime powers** · [Proof and coefficient bounds](sieve/odd-rays.md) · [Lean endpoint](sieve/OddDescent.lean) · [Lean telescoping](sieve/OddTelescope.lean) · [Certificate](sieve/audit_odd_rays.py)

A smallest missed odd modulus on a fixed support needs at most one repeated prime. Periodic calculations now handle all exponent combinations on the 57 supports containing at least two of the six odd primes through 17 and no other odd primes. The proof extends the earlier doubling argument to odd indices and even first coefficients.

![Two lower tests force a common endpoint](sieve/odd-rays.svg)

**Equal columns are enough** · [Proof](sieve/column-derivative.md) · [Lean weighted sum](sieve/ColumnDerivative.lean) · [Checks](sieve/audit_column_derivative.py)

A second comparison lets two nonzero sign contributions cancel. At the nonsquarefree levels 1421 and 2107, the same short calculation tests arbitrarily many outside primes, subject to one residue condition per prime. It covers both real and nonreal roots for the stated coefficients.

![The sign contribution cancels at 1421](sieve/column-derivative.svg)

**Which short products can have constant sign?** · [Proof and Lucas application](sieve/sparse-sign-survival.md) · [Small exceptions](sieve/check_sign_torus.py)

For a fixed sine multiplier that is an odd prime, a new argument classifies the bounded products that can keep one sign at sufficiently large moduli. It also gives [eventual separation on fixed odd supports](sieve/odd-rays.md#6-why-only-finitely-many-odd-moduli-can-fail-on-any-fixed-support). The argument has no explicit cutoff.

![At 27, three signs vary while their product stays negative](sieve/sparse-sign-survival.svg)

These four research drafts were developed with extensive use of Astra 6.3. The linked Lean files verify specific implications. The broader arguments still require independent review.

**When the coefficient brings in an extra prime** · [Two sign columns](sieve/outside-pair.md) · [Lean linear step](sieve/OutsidePair.lean) · [Seven certificates](sieve/audit_outside.py)

For example, at $Q=92$ the earlier argument needed twice an odd multiple of 23. Two columns now give index 29 for every eligible $P$ and many odd multiples of 29 without 23. The proof still needs a passing test and must allow for the largest prime of the index returning. These are research drafts awaiting review, developed with extensive use of Astra 6.3.

![Two columns cancel at 29 while a binary reading survives](sieve/outside-pair.svg)

**Doubling with nonreal roots** · [The argument](sieve/quarter-bridge.md) · [Checks](sieve/audit_quarter_bridge.py)

When $4\mid Q$, one successful test at an odd part $m>3$ handles every $2^a m$ with $a\ge1$ above an explicit bound of order $\sqrt Q$. We have no proof that every odd part passes.

![The quarter pattern between the two constant sign choices](sieve/quarter-bridge.svg)

**What a general proof must overcome** · [Small-prime tests](sieve/local-screen.md) · [Checks](sieve/audit_local_screen.py) · [Simultaneous class-group constraint](sieve/orbit-weight.md)

The final cyclotomic factor can look square at every small prime at once. Working with its separate algebraic factors instead forces several symmetries to coexist at any sufficiently late failure in the coefficient classes specified in the note. No general contradiction is known here.

![Two small primes miss the nonsquare at 73](sieve/local-screen.svg)
![An example where three conjugate components each contribute at least thirteen dimensions](sieve/orbit-weight.svg)

**When a single index gives two comparisons** · [Proof draft](sieve/internal-pair.md) · [Three Lean implications](sieve/InternalPair.lean) · [Exact finite cases and recurrence checks](sieve/audit_internal.py)

For $Q=4u^2$ with $u$ odd, the new argument gives a witness at **every odd index from 9**, including for nonreal roots. The general rule in the draft also covers nonsquare coefficients at specified indices. It uses the equal binary readings of two factors to recover an interval of real signs, then tests the two constant possibilities separately. The new proof awaits independent review and is only partially formalized. Ian Doxsee used Astra 6.3 extensively.

![Two sign comparisons at index nine for P equal to one and Q equal to four](sieve/internal-pair.svg)

**Even first coefficients · Real and nonreal roots** · [Real-root progression](twisted-quarter.md) · [Two witnesses for nonreal roots](sieve/norm-cells.md) · [Trace calculation for both](sieve/trace-depth.md) · [Lean implications](sieve/TwinReturn.lean)

For $P\equiv2\pmod4$ and negative $Q\equiv1\pmod4$, a change of sign in the root of unity gives a progression with step $8D$. Here $D$ is the odd squarefree part of $(-Q)(P^2/4-Q)$. The step may depend on the sequence. The argument permits arbitrary extra prime factors and exponents.

![The two stages of the proof at P equal to 2 and Q equal to minus 3.](twisted-quarter.svg)

For even $P$ and odd $Q$ with nonreal roots, keeping two signs separate can give **two distinct witnesses** at the same index. For $(P,Q)=(2,3)$ the test in the draft selects one fifteenth of primes $q$ asymptotically at $30q$. It can also handle any prescribed finite run of exponents under the conditions in the proof.

![The sign test at index 105.](sieve/norm-cells.svg)

An exact calculation explains why the old unsigned test in part B stops at two odd index primes. It also gives every $2\cdot5^a7^b$ for $Q=35$, $P\equiv2\pmod4$ coprime to 35, $a,b\ge1$, on both sides of the real-root boundary.

![Raising exponents and adding a new prime have different effects.](sieve/trace-depth.svg)

These are research drafts developed with extensive use of Astra 6.3. Lean checks the final factor-to-witness implications. The sign counts, trace formulas and real-root progression await independent review. [Direct recurrence checks](audit_twisted.py) · [Character checks](check_eight_signs.py) · [Norm checks](sieve/audit_norm_cells.py)

**Two coprime norms for both signs of the discriminant** · [Proof draft](sieve/twin-norm.md) · [Lean implication](sieve/TwinNorm.lean) · [Tests](sieve/audit_twin_norm.py)

Two coprime nonsquare factors of an odd final factor force a first prime of odd multiplicity. Lean checks that implication without a discriminant sign condition. The written applications include selected squarefree indices at $Q=16q$ for odd $q$ and, for example, every $2\cdot 3^a r^b$ for $Q=3$, even $P$ coprime to 3, $r$ prime congruent to 11 modulo 12 and $a,b\ge1$. Neither application supplies a consecutive cutoff.

![Two norm factors and the prime of the index](sieve/twin-norm.svg)

**Lucas sequences · Both signs of Q and a second splitting** · [Theorems and proof](sieve/signed-cutoffs.md) · [Lean statements](sieve/CheckSigned.lean) · [Sampling and limitations](sieve/high-digit.md) · [Rebuild](sieve/verify_signed.sh) · [Transcript](sieve/signed-lean.txt)

For coprime integers $P,Q$ with $P^2>4Q$ and $v_2(Q)=2$ or $3$, **either sign of $Q$ now works**. From a calculable cutoff onward, every term has a prime outside the discriminant that appears for the first time to odd order. Lean also proves this for **all positive squares** with $v_2(Q)=4$ or $6$. The smaller cutoffs depend on the odd squarefree part of the quantity in the diagram. [See how to compute it](sieve/signed-cutoffs.md).

![For the same Q, different P can change the small cutoff. The green rays start at 13 and 7.](sieve/signed-cutoffs.svg)

Taking every $d$th term and dividing by $U_d$ transfers the theorem to matching coefficient pairs with arbitrarily high powers of two in $Q$. For every fixed base in the two signed valuation classes, all sufficiently large strides give a witness at **every index from 2**. The [limits on recovering the original binary test](sieve/high-digit.md) explain why this still leaves general multiples of 16 open. Ian Doxsee used Astra 6.3 extensively. Independent review is pending.

![At stride seven, indices 14 and 21 give witnesses at sample indices 2 and 3.](sieve/high-digit.svg)

**Lucas sequences · Recovering information modulo eight** · [Proof and index rule](sieve/norm-sixteen.md) · [Lean statement](sieve/CheckNorm.lean) · [Rebuild](sieve/verify_norm.sh)

At exactly four factors of two in $Q$, a norm calculation covers infinitely many indices for **every** coprime real-root pair, including nonsquare $Q$ of either sign. For example, take any odd squarefree multiple $m>3$ of three. At $P=47$, the theorem gives a witness at $2m$ when $Q=48$ and at $m$ when $Q=-48$. This result does not guarantee a consecutive tail for general nonsquares.

![The norm is 3 or 5 modulo eight, which rules out a square of either sign.](sieve/norm-sixteen.svg)

**Lucas sequences · Exact square criterion** · [Proof and example](sieve/square-criterion.md) · [Lean equivalence](sieve/SquareRelations.lean) · [Lattice argument](sieve/lattice-digit.md) · [Rebuild 38 modules](sieve/verify_lattice.sh)

For coprime coefficients with $P^2>4Q$ and $4\mid Q$, Lean proves that a witness is missing at any given $n>3$ exactly when $|U_n|$ can be multiplied by a set of distinct earlier absolute terms at proper divisors of $n$ to make a square. This test covers every index factorization. The new lattice construction below turns this criterion into a proof of consecutive cutoffs for positive $Q$ with $v_2(Q)=2$ or $3$.

![A missing witness produces a square product at index four.](sieve/square-criterion.svg)

**Lucas sequences · Consecutive cutoffs proved in Lean** · [Proof and bounds](sieve/four-families.md) · [Four families](sieve/CheckFamilies.lean) · [General statement](sieve/GeneralFamilies.lean) · [Rebuild](sieve/verify_families.sh) · [Transcript](sieve/families-lean.txt)

Take coprime integers $P,Q$ with $P^2>4Q$. For **every positive $Q$ divisible by 4 but not by 16**, Lean proves that every sufficiently late term has a prime outside the discriminant appearing for the first time to odd order. The cutoff works for both signs of $P$ and depends only on the odd squarefree part of $Q$. For odd $u$ the proof gives **every index from 13** for $Q=4u^2,12u^2$ and **from 25** for $Q=8u^2,24u^2$.

![Four families with every position covered starting at 13 or 25.](sieve/four-families.svg)

The [arithmetic construction](sieve/four-families.md) uses an explicit ideal to compare two integral pairings. [Adjustable bounds](sieve/GeneralPowers.lean) reduce the exponent of the divisor sum from 4 to $2+2/r$ for any positive integer $r$, with a constant depending on $r$. Ian Doxsee used Astra 6.3 extensively. Independent review is welcome.

![The ideal generated by A and y squares to the principal ideal generated by A.](sieve/ideal-step.svg)

[Earlier proof draft](sieve/split-four.md) · [Additional families and finite calculations](sieve/cutoff-lean.md) · [Separate argument for 5 when $Q=4u^2$](sieve/lehmer-even.md) · [Nonreal roots](sieve/full-columns.md)

![At index 35 the parity test takes two different values.](sieve/split-four.svg)

**Lucas sequences · Can smaller fields explain a late failure?** · [Removing many lower levels at once](sieve/deep-lucas.md) · [Stronger test for nonreal roots](sieve/short-signatures.md) · [Lean counting proof](sieve/ShortRank.lean) · [Rebuild](sieve/verify_cutoffs.sh)

**Lucas sequences · What survives when we remove inherited square classes?** · [New rank bound and its limits](sieve/sparse-frobenius.md) · [Lean integer test](sieve/ExactWitness.lean) · [Lean multiplicity bound](sieve/SparseMultiplicity.lean) · [Rebuild](sieve/verify_sparse.sh)

**Lucas sequences · Can earlier terms hide every new prime?** · [Integer test](sieve/escape-filter.md) · [Lean proof of the square-class restriction](sieve/FilteredMass.lean) · [Rebuild](sieve/verify_filtered_mass.sh)

If a term lacks a new prime of odd exponent outside the discriminant, remove the contributions from earlier terms by filtering on the small primes of the index. Our draft shows that the remaining integer must be a square times a factor of comparatively small logarithm. The missing step is to rule this out for all sufficiently large indices of one fixed sequence.

![Degree of the target factor before and after filtering](sieve/escape-filter.svg)

[Earlier witnesses at divisors](sieve/escape-forest.md) · [A conditional all-index argument](sieve/escape-global.md) · [Independent sign constraints](sieve/escape-complex.md) · [Exact tests](sieve/audit_escape_filter.py)

**Lucas sequences · One prime tests infinitely many indices** · [Proof draft](sieve/rank-independence.md) · [Residue calculation](sieve/audit_rank_independence.py) · [Lean descent](sieve/KummerDescent.lean)

Let $H$ be the first index where $q$ divides a term. Among primes with $2107\mid H$, our proposed test certifies a new prime of odd exponent outside the discriminant at **every** $Hq^a$, $a\ge1$, for about 99.979% of those primes. This conditional percentage also works across any fixed finite list with $2107$ dividing each first rank. Real and complex roots are both allowed. The general conjecture remains open.

![A single residue calculation testing every return in the example](sieve/rank-independence.svg)

[How the four readings work](sieve/one-sided-dyadic.md) · [The correction for opposite signs](sieve/oriented-trace.md) · [How far a sign cutoff must be from either end](sieve/end-budget.md) · [Lean grid lemma](sieve/GridEvaluation.lean)

**Lucas sequences · How one failure constrains every other sequence** · [Comparison proof](sieve/common-failure.md) · [Lean algebra](sieve/DyadicComparison.lean)

Take any fixed finite list of distinct normalized nonreal Lucas sequences with $Q\equiv2\pmod4$. Look at every sequence at both $N$ and $2N$. Our draft says that for every sufficiently large odd $N$, **at most one** of all those terms can lack a new prime outside the discriminant to odd order. Even a growing list is possible. A single isolated failure remains possible.

![Four changes in the signs around a circle](sieve/common-failure.svg)

**Testing all repeated primes together** · [Proof](sieve/every-repeat.md) · [Arbitrary moving angles](sieve/all-strides.md)

At a nonconstant sign pattern forced by a failure, a large space of missing unit signs must remain even after supplying all patterns from dropping a repeated odd prime. This estimate allows arbitrarily many primes and arbitrary exponents at odd conductors. The more general choice of local tests has a size restriction.

![Two differences remove both lower levels](sieve/every-repeat.svg)

![Reflected boundary changes factor into two pairs](sieve/all-strides.svg)

**What remains for the eventual question** · [Sampling and common multiples](sieve/stride-window.md) · [Lean checks](sieve/polynomial-window-lean.txt)

A paper height estimate reduces the problem for fixed coefficients to a finite range of samples for each large squarefree index. Lean checks the conditional reduction. The uniform witness theorem in that range is open.

![Two matched levels give one common multiple](sieve/stride-window.svg)

**Where divisor tests lose information** · [Simultaneous Jacobi tests](sieve/tower-barrier.md)

Even with fixed coefficients, all the indicated tests can pass at once when the term has a new prime to odd order. The argument includes both real and nonreal roots. These drafts used Astra 6.3 extensively and await independent review.

![What the three groups of tests can see](sieve/tower-barrier.svg)

**Lucas sequences · All large squares for a coefficient family** · [Proof draft](sieve/three-weight.md)

If $Q$ is a power of three from 9 onward, our draft gives a first prime divisor outside the discriminant with odd exponent at **every sufficiently large squareful index**. This includes all large perfect squares. The result assumes fixed coprime nonzero integer coefficients and a nontorsion root ratio. It also covers some mixed values of $Q$. The proof still needs independent review.

![Which primes first appear at index 100?](sieve/three-weight.svg)

**Lucas sequences · Which missing signs could explain a failure?** · [Projected rank](sieve/projected-rank.md) · [Removing shorter periods](sieve/primitive-gap.md)

For fixed nonreal roots with $Q\not\equiv2\bmod4$, consider an index $n$ where no new prime outside the discriminant occurs to odd order. Even after discarding the characters that cannot explain such a failure, the draft still requires at least a constant times $\sqrt n$ missing independent sign patterns when the number of distinct index primes is bounded. The primes and exponents may vary. A slower growth condition gives $n^{1/2-o(1)}$.

![Four samples preserve one change in a sign pattern](sieve/projected-rank.svg)

For two odd index primes, a separate draft tests whether shorter periods can account for the entire pattern. Under the stated sampling and group hypotheses they cannot, even when their least common multiple is the full period. Both bounds are necessary conditions for failure. We lack general upper bounds to contradict them.

![Two shorter periods combine into a pattern of full period](sieve/primitive-gap.svg)

Lean checks [composite-modulus counting steps](sieve/CompositeLine.lean), [cyclic inversion](sieve/CyclicInversion.lean) and [Mersenne orders](sieve/MersenneOrders.lean). The overall proofs await independent review.

**Lucas sequences · Every sufficiently large cube** · [Main proof draft](sieve/third-power.md) · [Two signs](sieve/odd-phase.md) · [Higher powers of two](sieve/four-q.md)

For each fixed nondegenerate Lucas sequence with coprime nonzero integer coefficients, our draft gives a new prime outside the discriminant occurring to odd order at every sufficiently large index where **each prime occurs at least twice and the largest at least three times**. The earlier three-copy argument required a common prime with $Q$. The starting point depends on the sequence.

![Three copies of the largest prime](sieve/third-power.svg)

For [squarefree indices with nonreal roots](sieve/moving-gap.md), the new tests permit missing signatures and remove the generator requirement. They still leave cases open, including products of two primes. The [Lean sign contradiction](sieve/OddPhase.lean) and [Lean Frobenius calculation](sieve/InertSign.lean) check intermediate steps. The number-field and height arguments await independent review.

![How a short period constrains the possible divisors](sieve/moving-gap.svg)

**Lucas sequences · Can one more sign rule out a square?** · [Inverse character](sieve/inverse-orbit.md) · [Second conductor](sieve/second-conductor.md) · [Squarefree tests](sieve/opposite-sign.md) · [Inert primes](sieve/inert-sign.md)

For a fixed sequence, our proof draft lowers the largest prime’s required multiplicity from four to **three** when the index shares a prime with $Q$ and every other prime occurs at least twice. The newer proof above removes the shared-prime restriction. A second space of square roots supplies the extra information.

![How a second space increases the number of comparisons](sieve/inverse-orbit.svg)

For nonreal roots with odd coefficients, a different argument tests indices $pq$ and $2pq$ with $3<p<q$ prime. Both primes can grow together. The draft requires a [binary rank test at the larger prime](sieve/opposite-sign.md) and sufficiently large $q$. For real roots, [two primes dividing the index](sieve/inert-sign.md) can sometimes force incompatible signs even at squarefree indices.

![Tripling the folded residues modulo 17](sieve/opposite-sign.svg)

![Two conflicting signs at index 1105](sieve/inert-sign.svg)

[Lean sign averages](sieve/MersenneBias.lean) and [Lean difference equation](sieve/ShiftEquation.lean) verify intermediate steps. The full arguments await independent review.

**Lucas sequences · How much repetition is enough?** · [Largest-prime bound](sieve/fourth-full.md) · [Complex roots](sieve/one-character.md) · [Quadratic descent](sieve/quadratic-orbits.md) · [Composite moduli](sieve/composite-negative.md)

For each fixed nondegenerate Lucas sequence with nonzero coprime integer coefficients, our new proof draft gives a first prime outside the discriminant with odd valuation at **every sufficiently large index where each prime occurs at least twice and the largest occurs at least four times**. This includes all sufficiently large fourth powers. It allows both real and nonreal roots. The starting index may depend on the sequence.

![Repetition at the largest prime and what remains open](sieve/fourth-full.svg)

For real roots, a quadratic field also lets us test a growing index prime without increasing the field degree. The [precise hypotheses](sieve/quadratic-orbits.md) include a lower bound on repetition. The [Lean descent](sieve/QuadraticLift.lean) and [sign average](sieve/OrbitBias.lean) check parts of the arguments. The arithmetic and height estimates still need independent review.

![The two cosets of squares for the prime 43](sieve/quadratic-orbits.svg)

**Lucas sequences · Which indices could still fail?** · [A factor of three](sieve/three-sign.md) · [Sparse products](sieve/sparse-products.md) · [Missing signatures](sieve/sparse-rank.md) · [Nonreal roots](sieve/original-angle.md) · [Audit](sieve/squareful-audit.md) · [Lean checks](sieve/sparse-lean.txt)

Fix a nondegenerate Lucas sequence with coprime nonzero integer coefficients. We seek a prime outside the discriminant that appears for the first time at the given index with odd exponent. For real roots, our proof drafts now imply that **every sufficiently late failure needs a prime at least five appearing exactly once in the index**. This covers all sufficiently large $3p^2$ and $6p^2$ for prime $p$, and allows any number of repeated primes.

![Illustration of the proof when three is the only prime occurring once](sieve/three-sign.svg)

The threshold may depend on the coefficients. The [earlier estimates](sieve/escape.md) cover sufficiently large squareful indices for real roots, and for nonreal roots when the coefficient product is even or nine divides the index. The unrestricted nonreal squareful case remains open. General squarefree indices remain open. The Lean checks verify parts of the new arguments. Independent review is pending.

![Using the same sign row twice](sieve/frobenius-signs.svg)

A separate argument constrains the unit signs that a squarefree failure would require. Small examples show why its size hypothesis matters.

![Small failure of the rank test after projection](sieve/folded-21.svg)

These are working papers awaiting independent review. Lean checks selected implications with explicit hypotheses. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, verification and writing.

**Lucas sequences · Four equal square classes are enough** · [Orbit proof and scope](sieve/square-orbits.md) · [Reflection](sieve/reflection-grid.md) · [Sign separation](sieve/isolated-jump.md) · [Depth three](sieve/edge-support.md)

The latest combined tests cover all **170 composite squarefree supports from 35 through 1200 coprime to six** for two coefficient families. For odd P and Q with Q congruent to 5 or 7 modulo eight, both index parities work and each odd prime can occur to any positive exponent. For Q divisible by four but not eight, the result here is at N and 2N. Both root types are allowed. The unrestricted theorem remains open.

![Four of six labels at 221 suffice without doubling](sieve/square-orbits.svg)

The reflection argument gives an explicit way to append a prime to any nonempty squarefree support coprime to six and force a nonsquare ratio. With no added prime the ratio test passed all 4,808,665 eligible composite supports through 20 million. A separate arithmetic step connects that test to a first prime of odd valuation.

![Four ways to extend a prescribed support](sieve/reflection-grid.svg)

One short relation between signs can distinguish all the cutoffs. At depth three, keeping track of collisions also allows larger steps between conjugates.

![Isolating a boundary at 1537](sieve/isolated-jump.svg)

![The overlap equations at 655](sieve/edge-support.svg)

These are computer-assisted proof drafts. The scripts check finite certificates. Lean verifies selected algebraic steps. The arithmetic needs independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, tests and writing.

**Lucas sequences · Where the comparison still loses information** · [Sign recovery](sieve/sign-recovery.md)

On the same 170 supports as the comparison below, unit signs distinguish every cutoff up to the two equivalent ends. Separating signs from the class group calculation raises the combined count from 100 to **121 of 170** for the specified odd coefficients and index parity. The cutoff check is finite. The arithmetic remains a proof draft. Lean checks a common-kernel argument. Ian Doxsee used Astra 6.3 extensively.

![The first 100 supports, then 13 and 8 more by two further comparisons](sieve/sign-recovery.svg)

**Lucas sequences · What can one test see when another fails?** · [A trace across the whole index](sieve/paired-support.md) · [Fourth powers](sieve/fourth-powers.md) · [Halving at composite indices](sieve/composite-half.md) · [What a missing pair means](sieve/paired-signs.md)

A new prime must appear to an odd power and stay outside the discriminant. For 655 the earlier character comparison has no usable character. Halving on an elliptic curve now gives a draft proof there for all admissible coefficients, including complex roots, and at every index made from positive powers of 5 and 131 and any power of 2.

![The least root at different real embeddings at 655](sieve/composite-half.svg)

The full trace rules out a square ratio for families with unboundedly many prime factors. Recovering that ratio from failure is a separate step. In a fixed comparison for odd coefficients, the three witness tests together cover 100 of 170 composite squarefree supports prime to six from 35 through 1200, with the index parity specified in the trace note. The union includes earlier results.

![A trace first separates at the eighth step at 329](sieve/paired-support.svg)

Even when every odd-order comparison loses a signal, a shift by four can retain it. Paired zeros in the ordinary character comparison also have a class number interpretation.

![A four-step shift detects a difference at 2321](sieve/fourth-powers.svg)

![One zero and a missing inverse pair give different information](sieve/paired-signs.svg)

These are proof drafts. Two Lean files check selected algebraic arguments. The arithmetic needs independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, checks and writing.

**Lucas sequences · Can several index primes work together?** · [Joint signs](sieve/joint-signs.md) · [Two ramified primes](sieve/joint-quartic.md) · [One prime with no bound on the number of other factors](sieve/odd-spectrum.md)

At 91 and 1729 the individual primes give no information in the doubling test. Taken together, their signs do. A different test handles 65 and an infinite family containing powers of 5. For odd coefficients with Q congruent to 5 or 7 modulo 8, the drafts cover both real and complex roots, with arbitrary exponents away from 2 and 3 under the stated index conditions. At 87211, one certificate accepts 1614 out of 1615 classes for **each** further prime. This fraction gives no density estimate for unrestricted indices.

![Three orbits at 91](sieve/joint-signs.svg)

![Joint tests with four positions](sieve/joint-quartic.svg)

![The odd component survives more factors](sieve/odd-spectrum.svg)

**Lucas sequences · Repeating the descent** · [Depth four and a failed shortcut](sieve/depth-four.md) · [A two-coordinate test at every depth](sieve/torsion-signs.md)

Keeping the signs of both coordinates lets us reuse one linear test at every halving. The computer-assisted draft gives all even P and both root types at every positive power of 39 specified primes and at twice those powers. The list includes 643, 691 and 1579. Two computations agree on the rank certificates. Lean checks selected algebraic steps. The arithmetic arguments need review, and the proposed universal range remains 31–606. Ian Doxsee used Astra 6.3 extensively.

![Two ways to handle a local choice](sieve/depth-four.svg)

![Two shared bits at 331](sieve/torsion-signs.svg)

**Lucas sequences · The exact Fibonacci answer** · [Proof and Lean declarations](sieve/fib-exact.md)

For a prime outside the discriminant appearing for the first time with odd exponent, the only positive Fibonacci exceptions are 1, 2, 5, 6 and 12. The Lean corollary specializes the existing theorem and checks every small index. Every squarefree index from 7 onward works.

![New Fibonacci primes through index 13](sieve/fib-exact.svg)

**Lucas sequences · One index prime for a whole family** · [Odd coefficients](sieve/odd-blocks.md) · [When four exactly divides Q](sieve/dyadic-blocks.md)

For odd coefficients with Q congruent to 5 or 7 modulo 8, choose any finite set of primes above 3. The draft gives infinitely many choices of one extra prime. Include it and any subset of the set to arbitrary positive exponents, with optional single factors of 2 and 3. The same choice works for real and complex roots. A second argument uses independent characters at primes above two to handle other families, including every odd squarefree index with largest prime 6301 and its double when four exactly divides Q.

![The degree-eight example with prime 1217](sieve/odd-blocks.svg)

![Pulling two independent classes back up the field tower](sieve/dyadic-blocks.svg)

**Lucas sequences · When square ratios are impossible** · [Four edges](sieve/edge-cycle.md) · [Binary lifts](sieve/depth-three.md) · [Forcing ratios with finite primes](sieve/polarization.md)

At depth exactly three a product of four sums gives a parity obstruction. The proof drafts allow several primes above two and identify unbounded families where the obstruction works, subject to the stated square-class conditions. Another draft strengthens a way to obtain those conditions. Lean checks the algebra of polarization. The number-field arguments await review. The proposed universal range remains 31–606. Ian Doxsee used Astra 6.3 extensively throughout this work.

![Why sign changes occur in pairs](sieve/edge-cycle.svg)

![A parity contradiction at 19](sieve/depth-three.svg)

![The two rotations used in polarization](sieve/polarization.svg)

**Lucas sequences · One global test for all index shapes**

The [block argument](sieve/block-dichotomy.md) gives equivalent formulations of the witness question for real and complex roots. At a first prime each conjugate factor has its own place of odd valuation. Grouping factors keeps those places distinct. This lets us work with a quartic over a larger field, or group all the way down to the field of the largest prime. The remaining task is to exclude the rational parameters that would yield a failure. [Lean checks](sieve/BlockDichotomy.lean) cover the grouping and parity deductions under explicit arithmetic hypotheses.

![An odd valuation survives grouping conjugate factors.](sieve/block-dichotomy.svg)

The [integer test](sieve/block-scan.md) uses one variable. A negative Jacobi symbol certifies a witness, and a witness guarantees some negative test. No fixed finite list of parameters works uniformly for every recurrence. The proof drafts give a common question to attack across coefficient classes. The proposed universal range remains 31–606.

![The two possible outcomes over a complete period.](sieve/block-scan.svg)

A [simultaneous congruence](sieve/block-neighbors.md) explains why tests at primes dividing both sets of neighboring Lucas terms can miss a nonsquare for every choice of coefficients. Ian Doxsee used Astra 6.3 extensively.

![At 667 four neighboring Lucas terms see only square residues.](sieve/block-neighbors.svg)

**Lucas sequences · A reflection that works across prime powers**

The [adaptive comparison](sieve/adaptive-layer.md) changes the size of the shift when a fixed test loses information. At $N=Mq^e$ with $M>1$ odd and $q$ a prime larger than all prime factors of $M$, it excludes every prefix matching the inverse target for all sufficiently large $e$ depending on $M,q$. This gives the desired first prime of odd valuation at $N,2N$ for $Q\equiv2\bmod4$ and either root type under the usual coprimality and nondegeneracy assumptions. A separate separation argument can use a large power of any prime. The rank estimates and arithmetic application are proof drafts.

![Each reflected pair contributes zero to the parity count.](sieve/adaptive-layer.svg)

For distinct odd primes $p<q$ with $pq>15$, [one system per larger prime](sieve/inverse-projection.md) excludes the inverse target through **$q\le15001$**, covering 1,535,627 pairs. This extends the reach of the linear test. The two-prime Lucas conclusion already had a different argument.

![A single projected solution cannot serve two smaller primes.](sieve/inverse-projection.svg)

The [character construction](sieve/free-support.md) starts from any finite set of odd primes. Add two carefully chosen compulsory primes and impose a coefficient congruence. For real roots with even $P$ or $4\mid Q$, the resulting family allows every positive exponent on those odd primes and any power of two. The chosen primes and congruence depend on the set.

![Differences turn the chosen character into a constant.](sieve/free-support.svg)

Lean checks the [nonzero correction](sieve/correction-lean.md), the [period calculations](sieve/period-lean.md) under their stated hypotheses and the [last reflection step](sieve/AdaptiveReflection.lean). The entire Lucas implication remains outside these checks. Ian Doxsee used Astra 6.3 extensively.

![The change in a correction bit at 225 rules out both extremes.](sieve/sieve-checks.svg)

**Lucas sequences · When three tests all go silent**

For one [explicit prime set](sieve/cancellation.md) the first three starting multipliers keep every one of 147,456 interior grid candidates at every exponent of the repeated prime. Twenty comparisons starting at 5 reject all of them. With twelve more comparisons starting at 4, the grid positions have pairwise distinct vectors. This is a counterexample to a proposed shortcut. It supplies no counterexample to the Lucas witness conjecture.

![Changing the multiplier breaks a cancellation among 625 prime factors.](sieve/cancellation.svg)

The [new Lean package](sieve/grid-lean.md) proves that a full prefix always cancels at mixed odd conductors. It also checks how the squarefree base and single-prime grid tests imply the zero-target conclusion through arbitrary powers. Those input tests remain separate proof obligations.

![The full prefix cancels by filtering two primes at a time.](sieve/grid-lean.svg)

The [two-prime argument](sieve/short-directions.md) excludes the inverse target for several infinite families, including twin primes with product above 15. The [character argument](sieve/three-anchors.md) uses earlier cyclotomic values at primes already in the index to certify whole families of higher indices. It includes the real-root example $P=2,Q=-625$ under explicit prime conditions. Both are proof drafts for review. Ian Doxsee used Astra 6.3 extensively.

![Two interval directions become small simultaneously.](sieve/short-directions.svg)
![The three equations are inconsistent for all choices of exponents.](sieve/three-anchors.svg)

**Lucas sequences · Why arbitrarily high powers can be easier**

For $N$ odd with at least two distinct prime divisors, the [grid argument](sieve/grid.md) removes a repeated prime and tests the same cutoff one level down. Two different removals can pin down that cutoff completely. One removal leaves periodic tests in the exponent. For $Q\equiv2\bmod4$ this gives the proposed witness at $N,2N>30$ whenever the product of the distinct primes is at most 15001, including arbitrary positive powers of 3, 5, 7 and 103 together. The [Lean replay](sieve/spacing-lean.md) checks the arithmetic correction and a congruence step. The exponent calculation is computer-assisted.

![The two ways to lower a conductor of 225 leave only extreme cutoffs.](sieve/grid.svg)

A [two-prime criterion](sieve/two-prime-separation.md) separates every pair of cells subject to size and binary rank conditions. A [gap theorem](sieve/fold-gap.md) separates nearby cells when the largest prime repeats and the lower conductor separates every cell.

![Two labels can coincide at the large prime but separate at the original modulus.](sieve/two-prime-separation.svg)
![A larger multiplier distinguishes a reflected pair.](sieve/fold-gap.svg)

The [returning-prime test and descent calculations](sieve/matched.md) extend the proposed range for all admissible Lucas sequences from 31–500 to **31–606**. These proof drafts rely on the earlier arithmetic and geometric arguments. Independent human review remains important. Ian Doxsee used Astra 6.3 extensively.

![The parity of the returning prime in the remaining sign cell.](sieve/matched.svg)

**Lucas sequences · Can an interval sieve leave no room for a square?**

An angle can move through a whole interval without changing any sign. Treat that interval as one cell. For odd $N$ with at least two distinct prime factors, the [spacing theorem and verifier](sieve/spacing.md) give a growing lower bound on the separation of surviving cells. Through $N=15001$ the exact comparisons distinguish every cell after identifying the two extreme cells. For $Q\equiv2\bmod4$ the target is absent on all 5,700 such conductors from 21 through 15,001. The draft thus gives witnesses at $N,2N$ in that class for both root types, including 1,373 conductors with repeated factors.

![Four tests eliminate every candidate at 35 for Q twice an odd integer.](sieve/dyadic-target.svg)
![The spacing bound alone eliminates four neighbors of the reference at 35.](sieve/spacing.svg)

The [sector calculation](sieve/ternary.md) bounds candidates across the middle of the interval. [Exact shifts](sieve/exact-shifts.md) restrict the remaining upper-end cases at two primes. [Local examples](sieve/local-limits.md) show why global arithmetic is needed even if every sign cell can be distinguished.

![A translated test changes parity when the endpoint moves.](sieve/ternary.svg)
![A short shift forces a divisibility condition.](sieve/exact-shifts.svg)
![A nonsquare passes every prescribed local test but falls between consecutive squares.](sieve/local-limits.svg)

These proof drafts and finite computations await independent review. The spacing theorem allows unbounded indices. The 26-row computation has a finite range. The all-coefficient range remains **31 through 500** in the drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with research and verification.

**Lucas sequences · Two ends of the interval and a first square ratio**

At $pq$ and $2pq$ above 30, take odd primes $p<q$ and assume $P$ is even or $4\mid Q$. The [first strip](sieve/firststrip.md) proves a first prime divisor of odd valuation outside the discriminant when the sign cutoff lies strictly between 0 and $q$ and the prefix is nonempty. It works for every such pair, even when $q$ itself can return. The [opposite strip](sieve/upperstrip.md) covers the short nonempty suffix for $p\equiv3,5\bmod8$. The notes give precise angle tests. The first also explains sampling at arbitrary exponents and projection from more prime factors.

![The moving multiplier detects a quadratic character.](sieve/firststrip.svg)
![What remains when measured from the opposite end.](sieve/upperstrip.svg)

At $3q$ and $6q$ the [odd-coefficient argument](sieve/shifted3.md) compares two prefixes against a moving reference. A [counterexample at 85](sieve/orbit-pq.md) explains why three doubling orbits alone cannot extend the earlier proof. [Lean checks](sieve/switches-lean.md) cover the counterexample and derive threshold counts and the odd-list descent. The small tables at [five](sieve/FirstStripFive.lean) and [seven](sieve/FirstStripSeven.lean) have separate Lean proofs.

![Ranges for the two shifted sign tests.](sieve/shifted3.svg)

At $p,2p$ with $Q\not\equiv2\bmod4$, the [simultaneous annihilator](sieve/annihilator.md) and [five further certificates](sieve/ratio-last.md) force the adjusted conjugate ratios to be squares under failure, for all 424 primes $17\le p<3000$. This removes a class-number assumption in that step for those primes. Ruling out failure needs further arguments. A [telescoping identity](sieve/binary-tangent.md) supplies one ingredient of the second tangent calculation for an infinite family.

![At 277 the calculation descends to a cubic field.](sieve/annihilator.svg)
![The types of certificates for all 424 primes.](sieve/ratio-last.svg)
![The sum over a doubling orbit telescopes.](sieve/binary-tangent.svg)

These are proof drafts, computations and partial formalizations. The all-coefficient witness range in the drafts remains **31 through 500**. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

**Lucas sequences · Every index from 31 through 500 in the proof drafts**

At **277 and 349** a known point had the very direction we hoped to exclude. [Subtracting its tangent](sieve/curvature.md) exposes a second direction. Two implementations exclude it at both primes. The [odd-degree argument](sieve/odd-bridge.md) also replaces two sextic field computations with cubic norm certificates. Together with earlier inputs and [sampling](sieve/count_bases.py) this covers the entire interval for real and nonreal roots. The proofs still need independent mathematical review.

![A second tangent distinguishes the hypothetical point from a known one](sieve/curvature.svg)

**A test for arbitrarily large primes.** At [three times a prime](sieve/edge3.md), a missing witness would force successively larger powers of two into the same integer. The test works even when an old prime returns. It covers the stated interior angles at $3q,6q$ for even $P$ or $4\mid Q$. With [sampling](sieve/edge3.md#5-unbounded-exponents-including-both-odd-coefficients), every coefficient parity is eligible at $2^e3^a q^b$ when $a\ge2,b\ge1,q\ge11$ prime. The condition on the sampled angle still matters.

![Successive tests at three times 47](sieve/edge3.svg)

Lean verifies [both threshold inductions](sieve/third-step.md), [projection to divisors](sieve/levels-lean.md) and [why some complete periods always cancel](sieve/unit-blocks.md). The arithmetic and geometric inputs remain paper proofs.

[Combining the shifted sign tests](sieve/prime-signs.md) removes the angular bounds from the shallow prime-center arguments under odd ordinary class number. A [four-term cycle](sieve/cycle.md) increases the rational obstruction at plus one from 24 to 34 of the 48 invertible classes modulo 144. In the separate all-coefficient criterion, inertness and full digit rank are still required.

![Alternating extrema in a cycle of four square roots](sieve/cycle.svg)

[A triangle using the known square](sieve/triangle.md) narrows that conditional criterion to 22 residual classes modulo 720. The general theorem for all indices above 30 remains open. Ian Doxsee used Astra 6.3 extensively for the proofs, code and exposition.

![Three-term test using the rational point](sieve/triangle.svg)

**Lucas sequences · A proof for every sign cutoff and twelve new composite families**

The [two-mask theorem](sieve/two-masks.md) detects every proper prefix of real signs at **every prime $p\ge5$**. Two tests suffice, selected by the number of factors of two in an interval length. For even $P$ or $4\mid Q$ it forces any failure at $p,2p$ into the two outermost angular intervals. For $4\parallel Q$ and $p\ge17$, odd ordinary class number now suffices for **both** signs of the discriminant. [Lean checks](sieve/mask-lean.md) verify the arithmetic of both tests and part of the previous shallow argument.

![The cut chooses a pair of parity tests at 23](sieve/two-masks.svg)

At [the shallow center minus one](sieve/paired.md), a new powers-of-two argument excludes equal square classes at every prime $p\ge13$. Pairing a square root with its Frobenius conjugate fixes the same sign choice at every place above two.

![Each doubling eliminates one of the two lifts](sieve/paired.svg)

The [opposite center](sieve/plus.md) has the corresponding obstruction in **24 of 48** invertible classes modulo 144. Together the results give an [all-coefficient criterion](sieve/plus.md#4-putting-the-centers-together) under explicit field and congruence hypotheses. For example it covers $2^a587^b$ for every $a\ge0,b\ge1$. A general proof at all prime indices remains open.

![The 24 residue classes in pairs of opposite signs](sieve/plus.svg)

The [twelve new families](sieve/twelve.md) complete the table of **108 odd squarefree composite supports from 21 through 499**. Each permits arbitrary positive exponents and any power of two. The [second implementation](sieve/audit-twelve.md) agrees on all 48 curve cases. A [general criterion](sieve/central-rank.md) explains when splitting primes can control the relevant class-group obstruction. With the second tangent above, the combined drafts cover **31 through 500**.

![A splitting prime distinguishes two classes at 145](sieve/twelve.svg)

These are proof drafts for external review. The global arithmetic and geometric descent have not been formalized end to end. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks, writing and formalization.

**Lucas sequences · Reducing the index-31 question to squarefree indices**

The [proof draft at 45, 75, 90 and 150](sieve/last-four.md) would close all four remaining exceptions to the reduction. Two implementations agree on all 18 local cases. [Lean](sieve/PrimeBases.lean) verifies that, **given the listed arithmetic inputs**, a witness at every squarefree index above 30 for every admissible sequence is equivalent to a witness at every index above 30. For one fixed recurrence the squarefree tests must also include the supported samples of that recurrence. The infinite squarefree assertion remains open.

![Choosing a base for each index supported on 3 and 5](sieve/last-four.svg)

[Moving the four branches](sieve/gram.md) removes the residue restriction on the prime for even $P$ under inertness of two and full digit rank. Under these field assumptions the combined drafts now cover **all coefficients** at $2^a p^b$ for $p\ge17$, $a\ge2$ and $b\ge1$.

![Two overlap contradictions at 23](sieve/gram.svg)

The [new ratio obstruction](sieve/shallow.md) works for **every prime from 17 onward** at $v_2(1/z)=2$. It uses one global half. For $4\parallel Q$ at $p$ and $2p$ this drops the inertness assumption under full digit rank and also allows a stated range of rank deficiencies. For real roots odd ordinary class number suffices. Establishing the requisite square ratios at failure in full generality remains open.

![The last power detects the obstruction at 3511](sieve/shallow.svg)

A [short recurrence for sign vectors](sieve/short-kernel.md) also permits a deficient digit rank in some deep cases, including the two-prime conductor 299.

![Two consecutive zeros suffice in a space of dimension two at 299](sieve/short-kernel.svg)

A [relative unit index argument](sieve/orbit_index.md) reaches four odd factors at **1155, 1365, 1995 and 2145**, with arbitrary positive exponents on those primes and any power of two. A [second implementation](sieve/audit-orbit_index.md) checks the ranks and all 20 curves. The index lemma permits more factors. The numerical conditions still need proof in general.

![Two triples of branch indices at 1155](sieve/orbit_index.svg)

[Lean verification and limits](sieve/orbit-lean.md) records the compiled symmetry, descent and trace lemmas. These are research drafts for external review. The arithmetic and geometric hypotheses have not been verified end to end. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, formalization, testing and writing.

**Lucas sequences · Two odd orbits and four remaining tests**

The [new descent](sieve/orbits.md) gives proof drafts at **163, 397 and 491**, including all powers of each prime times arbitrary powers of two. With the second tangent the prime families cover **all 89 primes from 17 through 499** for both real and nonreal roots. The key change is to compare conjugates and arrange the branches in two odd orbits. This makes the comparison available again after every halving. See the [second implementation and limitations](sieve/orbit-audit.md).

![The two cycles of length three at 163](sieve/orbits.svg)

A [symbolic calculation](sieve/one-unit.md) replaces one final binary test with a single trace identity for every prime $p\ge17$. The full application still requires the stated unit, splitting and coefficient conditions. The same method works in 120 residue classes modulo 385 at the even centers.

![Real signs and the trace give incompatible parities](sieve/one-unit.svg)

The [composite proof draft](sieve/composite-halves.md) covers **96 of the 108 odd squarefree composite conductors from 21 through 499**, including 81 pairs and 15 triples. Each allows arbitrary positive exponents on those odd primes and any power of two.

![At 55 a returning prime cancels from the ratios](sieve/composite-halves.svg)

In particular 21 gives 63 and 147. The [Lean reduction](sieve/PrimeBases.lean) now leaves all squarefree indices above 30 together with 45, 75, 90 and 150, conditional on the earlier bases and 21. [Integral halving in Lean](sieve/halving-lean.md) checks the elliptic iteration and synchronization from explicit hypotheses. The global arithmetic and higher-genus arguments still need external review and formalization.

![Two of the six tests follow from 21](sieve/after21.svg)

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, programming, formalization and writing.

**Lucas sequences · Four conjugates and descent at two**

The [new draft](sieve/half.md) uses one binary calculation to treat every admissible recurrence at once. For **84 of the 89 primes from 17 through 499**, it gives a new prime of odd valuation outside the discriminant at every $2^a p^b$ with $a\ge0,b\ge1$. The same first four conjugates suffice throughout these Lucas cases. Two independent [implementations](sieve/rational_halves.py) [agree](sieve/audit_rational_halves.py). The five gaps are failures of a class number hypothesis. The general criterion still needs a proof or replacement beyond the tested cases.

![Coverage by prime, including five open cases](sieve/prime-position.svg)

The [Lean checks](sieve/conjugates-lean.md) cover the four-conjugate construction and the local digit identity, including nonunits. The global descent and its computational certificates remain paper and code arguments.

![Halving reduces the local depth to one](sieve/half.svg)

At 13 a [second proof](sieve/thirteen.md) uses elliptic curves at 7. Both calculations isolate $(P,Q)=(\pm1,2)$ at index 13 as the only exception in the entire $2^a13^b$ family with $b\ge1$. This gives 26, 169 and 338. The [conditional Lean reduction](sieve/PrimeBases.lean) now leaves all squarefree indices above 30 and just **45, 63, 75, 90, 147, 150**. See [output](sieve/prime-bases-lean.txt).

![A second calculation at 13 finds the exceptional rational parameter](sieve/thirteen.svg)

Separately, [one unrestricted prime](sieve/large-prime-rotation.md) gives a complementary asymptotic criterion for returning primes with complex roots. Under the stated inversion hypothesis the largest prime in the odd part of the first index can be arbitrarily large if the product of the next three is at most $q^{1/12}$.

![The rotation calculation when two progressions align](sieve/large-prime-rotation.svg)

All these results are drafts for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization, verification and writing.

**Lucas sequences · The first universal index and eight remaining tests**

[Which positions work for every sequence?](sieve/through-thirty.md) The new computer-assisted proofs put **11** first. The witness prime may depend on the sequence and index. It must be new, avoid the discriminant and have odd multiplicity. The claims apply to both signs of the discriminant. [Lean verifies counterexamples](sieve/low-failures.md) at all ten earlier positions and at six more, including 30. Ian Doxsee used Astra 6.3 extensively.

![Status of all indices through 30.](sieve/through-thirty.svg)
![At 30 the Pell sequence acquires a new prime with even valuation.](sieve/low-failures.svg)

[Eleven and twenty-two](sieve/first-eleven.md) use four conjugate factors. That trick also handles [17, 19, 23, 25, 29 and their doubles](sieve/more-covers.md), with [one extra calculation at 23 and 46](sieve/twice23.md).

![At 11 a single residue neighborhood needs one more digit.](sieve/first-eleven.svg)
![The three elliptic ranks for five conductors.](sieve/more-covers.svg)
![The extra computation at 23 leaves a parameter ruled out by coprimality.](sieve/twice23.svg)

[27 and 54](sieve/twenty-seven.md) need special care at the prime three. [49 and 98](sieve/forty-nine.md) use a number field of degree 21. Each pair controls infinitely many indices.

![Six neighborhoods at five for conductor 27.](sieve/twenty-seven.svg)
![Four neighborhoods at three for conductor 49.](sieve/forty-nine.svg)

Together these [reduce twenty additional tests to eight](sieve/through-thirty.md#what-remains-for-the-target-above-30). The infinite squarefree question remains open. [Lean checks the reduction](sieve/PrimeBases.lean) with the arithmetic proofs as hypotheses. These drafts await independent review.

![Eight exceptional test positions remain.](sieve/remaining-eight.svg)

**Returning primes.** [Independent dilates](sieve/many-directions.md) generalize the symmetry test to multiplicative subgroups. The [uniform version](sieve/growing-directions.md) allows the number of directions to grow with the prime, subject to the stated size and arithmetic conditions.

![Three directions depend on only two coordinates.](sieve/many-directions.svg)
![How intersecting conditions lowers the dimension.](sieve/growing-directions.svg)

**Lucas sequences · Eight universal positions and a symmetry test**

[The theorem draft and audit](sieve/universal.md) give a first prime divisor outside the discriminant with odd valuation at **28, 32, 36, 40, 44, 48, 52 and 60** for every admissible pair of integer coefficients, with either sign of the discriminant. Each base gives an infinite family. The [Lean reduction](sieve/EightIndices.lean) assumes these eight statements and reduces the all-indices goal above 30 to squarefree indices above 30 and twenty further tests. The arithmetic proofs are computer-assisted drafts awaiting independent review. Ian Doxsee used Astra 6.3 extensively.

![Eight bases and a sample lifting 44 to 968.](sieve/universal.svg)

[The two new positions](sieve/two-primes.md) use four elliptic curves over two real cyclotomic fields. At 52 the first base-three digit alone leaves one case.

![Eleven tangent tests succeed immediately. One needs a second digit.](sieve/two-primes.svg)

The [second descent at 36](sieve/descent36.md) and the [height and numerator audit](sieve/height-audit.md) give alternative checks at 28, 36 and 48.

![Two possible sign patterns in the descent at 36.](sieve/descent36.svg)

[Two of seven twists](sieve/fewer-twists.md) at 40 and 60 can be dropped. [One obstruction at every 12p](sieve/quarter-12p.md) extends the sign calculation under explicit parity and valuation conditions.

![One unit rules out a split sign pattern at 60.](sieve/fewer-twists.svg)
![The parity test at 12 times five.](sieve/quarter-12p.svg)

For a prime $q$ first dividing at $H=2^c h$ with $h\ge5$ odd and nonreal characteristic roots, the [mixed difference argument](sieve/symmetry.md) shows that a failure at any $Hq^b$, $b\ge1$, requires at least $\log_2((q+1)/2)$ missing sine-signature dimensions for sufficiently large $q$. It gives a separate criterion requiring no signature computation. [An alternative using progressions](sieve/agreement.md) gives stronger bounds outside a small exceptional set. Neither result resolves unrestricted eventuality.

![Two ways of pairing the corners of a mixed difference.](sieve/symmetry.svg)
![Assigning four primes to four boundary terms.](sieve/agreement.svg)

**Lucas sequences · When the primes in the index can change**

A witness is a prime outside the discriminant that first appears at index $n$ and divides the term an odd number of times. Take coprime nonzero integer coefficients $P,Q$ in $U_{k+2}=PU_{k+1}-QU_k$, with $U_0=0,U_1=1$ and nontorsion root ratio. These are **proof drafts for independent review**. Ian Doxsee used Astra 6.3 extensively.

| Roots | Indices guaranteed a witness in the drafts | What still depends on the sequence |
|---|---|---|
| Real | [Every sufficiently large $2^b p^a$](sieve/twisted-prime.md) with odd prime $p$, $a\ge1$, $b\ge0$, for all sufficiently large $\lvert P\rvert$ at fixed $Q$ | The threshold on the index depends on the sequence |
| Real | [Every sufficiently large index with each prime exponent at least three](sieve/balanced-pade.md), and more generally $n/\operatorname{rad}(n)\ge C\varphi(\operatorname{rad}(n))$ | $C$ and the threshold depend on the sequence |
| Complex | [Every prime power $N$ and its double](sieve/linear.md) when $N>13Q/2$ | Sharp uniform coefficient in this paired statement |
| Complex | [Every $n=2^b p^a$](sieve/mixed-binary.md) above $13Q$, for any odd prime $p$, $a\ge1$, $b\ge0$ | Explicit bound in $Q$ |
| Either | [Every $4p$](sieve/four-prime.md) with prime $p\ge5$ if $Q\equiv2\pmod4$ | No further threshold |
| Either | [All sufficiently large $2^b p^a t$ with a dominant exponent](sieve/large-layer.md), for example $p=3$ and odd $t<3^{(a-3)/3}$ prime to 3 | One threshold per sequence for the stated range |
| Either | [Odd parts passing a bounded sign test](sieve/moving.md), with its coefficient and sampling conditions | Threshold depends on sequence and test weight |

**One moving prime with arbitrary exponents.** For $U_n=5^n-4^n$, the [root-of-unity argument](sieve/twisted-prime.md) gives witnesses for every sufficiently large $n=2^b3^c5^d p^a$ with $p>5$ prime. For $(P,Q)=(7,12),(13,32),(21,4),(23,128),(14,45)$ it gives all sufficiently large $2^b3^c p^a$ with $p>3$. The underlying criterion also gives some [two-prime examples](sieve/twisted-prime.md#5-two-moving-primes) with restrictions on one prime.

![Splitting degree twelve into two factors of degree six.](sieve/twisted-prime.svg)

For real roots the [Padé argument](sieve/balanced-pade.md) compares a putative square root in the real numbers and at primes dividing a fixed integer. At least one sign gets enough weight to force a contradiction. This leaves general prime squares open.

![Two ways to group the real and 3-adic signs.](sieve/balanced-pade.svg)

The [explicit height estimate](sieve/height-gap.md) gives a second test for square values, uniform over number fields. For a cyclotomic polynomial of degree $d$, the proposed upper bound on height times squared gap has improved from $200d$ to $3d$.

![Halving the gap from an even split quadruples the required height per degree.](sieve/height-gap.svg)

**All positive exponents on most prime sets.** [The latest proof draft](sieve/all-supports.md) counts a set of primes as bad if even one choice of positive exponents lacks a witness. Ordered by the product of their primes, almost all sets pass for **every** exponent choice, including exponent one. The argument allows real and complex roots and even [a growing range of coefficients](sieve/all-supports.md#7-the-coefficients-may-vary-too). It leaves open whether infinitely many sets fail for a fixed sequence.

![At indices 30, 60 and 90 the same prime set produces different answers.](sieve/all-supports.svg)

For [sets of a fixed number of primes](sieve/few-supports.md), a separate count gives a power saving. For example, among $p\le X$ the proposed number of primes failing at any $p^a$ is $O_\epsilon(X^{100/161+\epsilon})$ for each fixed sequence. A reciprocal sum converges even for a slowly growing number of distinct primes.

![Choosing which primes to vary in the two-prime bound.](sieve/few-supports.svg)

**Choosing a prime before its cofactor.** For almost every prime $p$, the [moving-prime draft](sieve/moving-prime.md) covers every $p^a M$ with $a\ge1$, $M$ odd and the product of its distinct primes at most $p^{0.09}$. For even $M$, only $a=2$ still needs a bound on the power of two at that scale.

![The three different tests for the exponent of the moving prime.](sieve/moving-prime.svg)

**Every index from five onward.** For coprime $P,Q$ with $P^2>4Q$ and $Q$ the square of twice an odd integer, [a proof draft using intermediate Lehmer terms](sieve/lehmer-even.md) gives a new prime of odd valuation outside the discriminant at every $n\ge5$. The example shows why four can fail.

![The intermediate terms between the Lucas terms for P equal to 19 and Q equal to 36.](sieve/lehmer-even.svg)

**Complete Lean proof of the height bound.** For a polynomial of degree $d$ with constant term one, all roots on the unit circle and some root of odd multiplicity, a square value in a number field requires $H\eta^2\le3d$. The [full theorem](sieve/gap-theorem.md) includes the more general inequality. Its proof combines [the product formula](sieve/gap-lean.md), [finite-place estimates](sieve/gap-branch.md), [polynomial construction](sieve/gap-build.md) and a mean-square estimate. Applications to Lucas sequences still require their own arguments.

![Constructing the approximation by matching coefficient lists.](sieve/gap-build.svg)

![Removing coefficients one at a time in the mean-square estimate.](sieve/gap-theorem.svg)


![An example of the height split across two places.](sieve/gap-lean.svg)

![Choosing the sign at the prime two when both candidates agree modulo two.](sieve/gap-branch.svg)

**Odd prime powers for an even first coefficient.** With real roots, $4\mid P$ and $Q$ an odd square, the [quarter-interval draft](sieve/quarter-lift.md) gives a witness at every odd prime power greater than three. It uses four tests to force one more base-five digit at a time.

![Two tests force the next base-five digit to vanish.](sieve/quarter-lift.svg)

**A stronger obstruction at two primes.** The [Frobenius calculation](sieve/frobenius-lift.md) rules out longer square relations between conjugates. At $p^2$ or $pq$ a failure in the remaining real cases would force class-group 2-rank at least a constant times $(\log n)^2/\log\log n$ for large $n$. This is a necessary condition. The required upper bound is open.

![Separating a sparse product into short intervals.](sieve/frobenius-lift.svg)

**Complex roots with a large repeated part.** Write $m$ for the product of the distinct primes of $n$. With at least two odd prime factors, largest prime $q$ sufficiently large, and $n/m\ge C(P,Q)\varphi(m)$, [the quartic argument](sieve/quartic-return.md) forces $q\equiv-1\bmod24$ at any failure. An [odd-degree sign test](sieve/odd-return.md) excludes more cases under explicit hypotheses.

![How four local signs force a strict majority.](sieve/quartic-return.svg)

![Two small sign matrices illustrate the additional test.](sieve/odd-return.svg)

**Squarefree indices.** For real roots and $Q=\pm8a^2$ or $Q=\pm16a^2$ with $a$ odd, [two coprime factors](sieve/squarefree-signs.md) give a witness at **every odd squarefree composite** index. This includes all products $pq$ of distinct odd primes. The draft also covers $v_2(Q)=2$, certain prime indices and some even indices.

![How reducing the two factors modulo eight rules out a square.](sieve/squarefree-signs.svg)

**Repeated factors.** The [mixed-index proof](sieve/mixed-signs.md) covers every odd squareful index with at least two distinct primes when $Q=-2^b$, $b\ge2$. It extends to negative squares with specified prime divisors and has a separate even-index test.

![The local and real estimates at index 75 give incompatible bounds.](sieve/mixed-signs.svg)

**Matching the signs of square roots.** A [test at the coefficient primes](sieve/branch-signs.md) works even for some nearly equal integer roots. An [extension to irrational roots](sieve/negative-signs.md) covers every odd prime power with exponent at least two when $Q=-2^b$, $b\ge2$ and $P>0$ with $P-Q\not\equiv-1\bmod8$. The notes give additional families and explain how the signs can split.

![When the roots are 21 and 20 the primes 3 and 7 must agree.](sieve/branch-signs.svg)

![Matching one sign at the real place and at two.](sieve/negative-signs.svg)

**Cube-full indices.** The [auxiliary-prime proof](sieve/missing-characters.md) gives eventual witnesses for complex roots when $PQ$ is even or $9\mid n$, with every index prime appearing at least three times. Together with the earlier real-root result, that leaves the complex case with both coefficients odd and $3\nmid n$ for this index family.

![Independent signs from the first negative positions of sine functions.](sieve/missing-characters.svg)

A separate [analysis of sign orbits](sieve/orbit-rank.md) shows how few square relations could survive at a complex return and gives a test for the remaining coefficients.

![The seven nonzero linear forms in three dimensions and their possible orbits.](sieve/orbit-rank.svg)

**Two elementary tests.** [Short periods](sieve/signature-periods.md) give independent unit signatures of rank $\gg q^{3/5}/(\log q)^{2/5}$, lowering the repeated part needed for the complex-root result. For real roots with $4\mid Q$ and $Q\equiv\pm2\bmod5$, the [modulo five test](sieve/squarefree-signs.md) gives every $p^a>3$ with $p\equiv3\bmod4$. Both are proof drafts.

![Two short periods in the signature matrix.](sieve/signature-periods.svg)

**Complex roots and odd coefficients.** In the remaining cube-full case a counterexample would need [many missing unit signatures](sieve/jump-rank.md). For the largest index prime $q$, the deficiency would be at least a constant times $q^{1/3}$ for large $q$. At the cube alone, the number of additional missing dimensions would be at least a constant times $q^{4/3}$. This is a necessary condition in a proof draft. The required upper bound remains open here.

![Four rows distinguished by jumps in the sign pattern.](sieve/jump-rank.svg)

![A sign change that cannot be explained by the lower level.](sieve/jump-layer.svg)

**Lean application to prime powers.** [The checked geometric-sum theorem](sieve/gap-power.md) handles both signs and all lengths over number fields. For a positive height and weight gap, one cutoff in the exponent suffices for all prime bases. It proves nonsquareness of the factors. First occurrence still needs an arithmetic argument.

![The degree is one less than the length, giving a strict inequality even at the threshold.](sieve/gap-power.svg)

**How many index patterns matter?** [A Lean-checked reduction](sieve/index-reduction.md) shows that a universal cutoff of 30 is equivalent to covering every squarefree index above 30 and just 28 additional indices, each over all admissible coefficients. Sampling preserves the witness and changes the coefficients. The cutoff itself remains conjectural.

![Sampling every third term changes the index and coefficients but preserves the new part.](sieve/index-reduction.svg)

**A shared proof for both root types.** The [neighboring-index argument](sieve/four-complex.md) covers every odd squarefree $m$ with at least two prime factors. It gives witnesses at $m,2m$ if $Q\equiv4\bmod8$, and at $4m$ if $Q\equiv2\bmod4$. This proof draft has no size cutoff.

![The signs at indices 5 and 6 contradict the required sign reversal.](sieve/four-complex.svg)

**What remains after sampling?** [New Lean equivalences](sieve/support-tail.md) separate the fixed-sequence question from the uniform cutoff conjecture. Even with eventual results for every fixed sample and every fixed prime set, one must still exclude failures where the sampling step and the squarefree index grow together.

![Prime squares move both the step and the squarefree index.](sieve/support-tail.svg)

**Partial results at 32 and 48.** [Elliptic descent](sieve/lowpowers.md) gives a witness at 32 for even $Q$ and at 48 unless $24\mid Q$. The argument covers both root types. The three ranks are checked by hand and with PARI/GP. Neither index is fully resolved.

![The two remaining conditions on the recurrence coefficient cannot both occur.](sieve/lowpowers.svg)

**Testing all divisors together.** [An explicit radical inequality](sieve/radical-budget.md) uses $U_mV_m=U_{2m}$ to track new primes occurring exactly once. The inequality is unconditional. Under rational $abc$ the draft gives a single eventual bound across all coefficient pairs when $\varphi(n)/n$ is bounded below. The argument for unrestricted indices requires a stronger rate.

![The divisors of 30 in the Pell sequence.](sieve/radical-budget.svg)

**Multiple first divisors.** The [Lehmer argument](sieve/many-witnesses.md) gives at least two new odd-valuation primes at every odd squarefree composite index when $Q=16a^2$ with $a$ odd. Both root types work. Further samples can give arbitrarily many witnesses as the sequence varies. The [Lean checks](sieve/four-neighbors.md) cover the neighboring-index contradiction and sampling step of the earlier Lucas argument, assuming the arithmetic tests.

![Orders 15 and 30 supply distinct primes 89 and 59 at index 15.](sieve/many-witnesses.svg)

**A test for real roots.** Fix $Q$ with $v_2(Q)=3$, or $v_2(Q)=4$ and $Q/16\not\equiv5\bmod8$. The [discriminant test](sieve/discriminant-split.md) gives witnesses simultaneously at every odd squarefree index greater than one for a density-one set of eligible $P$. The draft also covers powers of primes congruent to three modulo four for a wider range of $Q$.

![A discriminant prime rules out the last candidate for P equal to 17 and Q equal to 56.](sieve/discriminant-split.svg)

**A test for complex roots.** For a prime $q$ first appearing at $H$, the [angle argument](sieve/divisor-angle.md) bounds the possible failing exponents in $Hq^b$ under explicit congruence and divisor conditions. For instance it gives witnesses at every $25\cdot199^b$ with $b\ge1$ when $(P,Q)=(1,8)$.

![An angle leaves the required quadrant at the third divisor.](sieve/divisor-angle.svg)

**When seven first appears at four.** For either parity of each coefficient with complex roots, the [exponent bound](sieve/divisor-angle.md#a-case-independent-of-coefficient-parity) leaves only finitely many possible failures at $4\cdot7^b$ if seven first occurs at four outside the discriminant. For $(P,Q)=(11,113)$ the argument rules out all failures there for $b\ge1$.

![The allowed size of the sine drops sevenfold at each step.](sieve/angle-chain.svg)

**Real roots and a prime power $Q\ge64$.** [Opposite signs](sieve/opposite.md) and [three positive roots](sieve/three-roots.md) cover sufficiently large odd indices where every prime occurs at least twice, apart from possible powers of a single prime congruent to three modulo four. The first draft uses cancellation at the two real embeddings. The second forces a local sign match and includes explicit bounds for some squarefree indices. Both are proof drafts for review.

![Opposite signs at two real embeddings cancel. ](sieve/opposite.svg)

![At least one of three signs must match. ](sieve/three-roots.svg)

**Returning primes with complex roots.** [The integer part of a returning angle](sieve/return-digits.md) uses signs from both Lucas sequences at several strides to bound the exponent in $Hq^b$. Its sufficient tests depend on the earlier index $H$ and the prime $q$. The counts in the figure compare finite tests on candidate pairs.

![Coverage of the returning-angle tests on a finite list.](sieve/return-digits.svg)

**Lean verification of local tests.** [One cyclotomic integer, two residue tests](sieve/cyclotomic-chain.md) proves the mod-eight calculation and neighboring-index residues under explicit hypotheses. Deriving all the hypotheses from a missing witness remains open in Lean.

![The factor at index 21 tested modulo 8 and 17.](sieve/cyclotomic-chain.svg)

**A limitation of finite tests.** [One more prime can change the answer](sieve/finite-tests.md) constructs complex-root sequences passing any fixed finite list of local square tests and any finite number of the indicated angular tests. A further prime proves that all the returning indices in the example have witnesses. The coefficients vary with the tests.

![A repeating angle keeps the jump nonzero.](sieve/finite-tests.svg)

**An infinite set of index primes for every sequence.** [The three-cycle argument](sieve/three-cycle.md) treats any fixed finite family of coprime nondegenerate Lucas sequences, including mixtures of real and complex roots. A common positive-density set of primes works for every nonempty product, with unrestricted exponents, even after multiplying by any member of a prescribed finite list. The density may be small. The proof draft includes an explicit example with $P=1,Q=2$.

![Two prime tests cover every position in a three-step cycle.](sieve/three-cycle.svg)

**Keeping prescribed residue classes available.** [A strengthening of the three-cycle theorem](sieve/free-residues.md) gives a single set of index primes meeting every reduced class modulo any preselected integer, with arbitrary products across the classes. The proof draft also preserves the usual proportions of splitting types in any preselected finite Galois extension.

![Eight admissible primes represent all coprime classes modulo 30.](sieve/free-residues.svg)

**One set of primes, every product.** [The odd-orbit argument](sieve/odd-orbit.md) gives a proof draft for both real and complex roots. Fix one coefficient, a finite set of required primes and a target prime density below one. For almost every coprime choice of the other coefficient, a prime set exceeding that density and containing the required primes works for **every** product above two with arbitrary exponents. The set can depend on the sequence. [Lean](sieve/OddOrbit.lean) verifies the abstract difference argument.

![Adding a new prime preserves variation on a three-position cycle.](sieve/odd-orbit.svg)

**The index picks the test prime.** [Inert primes in the companion sequence](sieve/inert-ladder.md) cover every odd squareful index above one for $(233,64)$. For $(1,6)$ the local test and the earlier linear bound together cover $p^k$ and $2p^k$ for every odd prime $p$ and every $k\ge1$.

![The index selects a companion term and an inert prime.](sieve/inert-ladder.svg)

**A conditional witness theorem in Lean.** [From character rows to a first divisor](sieve/orbit-witness.md) formalizes the quotient, the elimination of old factors and the transfer to the original sequence under explicit arithmetic inputs. The construction of the rows still requires a paper argument.

![Two equal quotient characters rule out a factor of eleven times a square.](sieve/orbit-witness.svg)

**Independent exponents at 2, 3 and 5.** A [finite certificate](sieve/signed-cycle.md) for $(P,Q)=(1,2)$ gives a witness at $2^a3^b5^cN$ for every $a,b,c\ge0$ and every nonempty product of primes from an explicit set starting at 479. Repetitions in $N$ are allowed.

![The negative residue correction compared with the possible vectors.](sieve/signed-cycle.svg)

**A complete Lean proof for both root types.** [Four tests for a congruence family](sieve/orbit-family.md) give a first prime of odd valuation outside the discriminant at every $n>2$ supported on the eligible primes. These include $2,3,5,11$ and infinitely many others. The theorem requires $Q\equiv54990P^2\bmod126281681$ and coprimality.

![At index 55 the same tests give witnesses for two different root types.](sieve/orbit-family.svg)

**No coefficient bound at a power of two times an odd prime.** For $Q\equiv2\bmod4$ the [proof draft](sieve/binary-prime.md) covers every $2^b p$ with $b\ge3$ and $p$ odd prime for either sign of the discriminant. Together with earlier work this covers every index above 30 having at most one distinct odd prime factor in this coefficient class.

![Two tests at 136 require incompatible parities.](sieve/binary-prime.svg)

**Every product in four classes modulo seven.** A [finite calculation and proof](sieve/states.md) for $(33,128)$ cover every $n>2$ except 3 when its prime divisors are all $2,3,4,5\bmod7$. For $(1,6)$ the same method isolates the possible old prime and covers all products in those classes with largest prime at most 5000 except 8, again for $n>2$.

![The calculation at index 2200 distinguishes both signs of a square.](sieve/states.svg)

**Four directions at squareful indices.** For $Q\equiv2\bmod4$ the [new argument](sieve/squareful.md) excludes both signs of a square at every $2^b N$ when $N$ is odd, has at least two distinct prime factors and each occurs at least twice. This gives a witness except for a possible returning prime. Lean checks the two final contradictions.

![The first sign row forces incompatible entries in the second.](sieve/squareful.svg)

**The threshold 30 on six prime bases.** The [finite certificate](sieve/deep-digits.md) for $Q\equiv2\bmod4$ covers every $n>30$ with all prime factors at most 13, with no exponent bound. A separate comparison covers every $31\le n\le20000$.

![Long blocks allow a finite check of unbounded exponents.](sieve/deep-digits.svg)

**A large power of two.** For $Q\equiv2\bmod4$ and $m$ odd with at least two distinct prime factors, the [block proof](sieve/binary-support.md) covers $2^b m$ whenever $2^b\ge16\operatorname{rad}(m)^2$. For squareful $m$, $2^b\ge8\operatorname{rad}(m)$ suffices.

![A block boundary forces an even count while one divisor requires odd parity.](sieve/binary-support.svg)

**Powers of three times a prime.** The [cubic trace argument](sieve/cube-trace.md) for complex roots and $Q\equiv2\bmod4$ covers $3^a q$ and $2\cdot3^a q$ whenever $a\ge3$ and the prime $q>3$ is neither $1$ nor $-1$ modulo $3^{a-1}$.

![Four possible sign patterns at conductor 27.](sieve/cube-trace.svg)

**Three and a second odd prime.** For coprime nonzero $P,Q$ with $P^2<4Q$ and $Q\equiv2\bmod4$, the [paired comparison](sieve/paired-27.md) completes the proposed proof for $3^a q^b$ and $2\cdot3^a q^b$ above 30, for any prime $q>3$ and $a,b\ge1$. A [finite certificate](sieve/audit_paired_27.py) covers the last congruence classes, including a possible returning prime. This is a computer-assisted draft for review.

![Aligning two periods in blocks of 27.](sieve/paired-27.svg)

**Mixed exponents and returning primes.** Assume nonzero coprime $P,Q$ and $Q\equiv2\bmod4$. Two computer-assisted proof drafts cover the following indices for both signs of the discriminant.

* [Inverse slopes](sieve/mixed-reflection.md) cover every $n>30$ divisible by four whose distinct odd prime factors have product at most 10,000. Exponents are unrestricted. [C++ certificate](sieve/audit_mixed_reflection.cpp). [Lean proof of the floor identity](sieve/MixedReflection.lean).
* [Returning primes](sieve/return-support.md) covers $R^u q^v$ and its double, $R=5,7$, $q>R$ prime, $u,v\ge2$. [Python certificate](sieve/audit_return_support.py).

![Two inverse slopes at 180.](sieve/mixed-reflection.svg)

![A congruence forced by a returning prime.](sieve/return-support.svg)

**Two ways to test mixed prime powers.** Take coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and odd primes $p<q$. These drafts cover the stated indices and their doubles.

* [Fourteen rational slopes](sieve/return-grid.md) handle $p^a q$ with $p\ge5$, $a\ge2$, $q\equiv\pm1\bmod p^a$. Together with the [result at three](sieve/paired-27.md) this covers every case in which the larger prime can return at this index shape. [C++ certificate](sieve/return_grid.cpp).
* [Quarter turns](sieve/quarter-turn.md) handle $p^a q^b$ for all $a,b\ge1$ if $q>65536$, $p^2\not\equiv-1\bmod q$ and a power of two is $-1$ modulo the odd part of $(q-1)/2$. This paper argument uses a symmetry of two intervals. [Illustrative check](sieve/audit_quarter_turn.py).

![Three lines used to partition the possible cutoffs.](sieve/return-grid.svg)

![Separating the four denominator steps by direction.](sieve/quarter-turn.svg)

**All multiplicities with odd radical at most 10,000.** Under $Q\equiv2\bmod4$ and nonzero coprime $P,Q$, the [combined proof draft](sieve/odd-radical.md) covers every $n>30$ whose distinct odd prime factors have product at most 10,000. The exponents, including that of two, can be arbitrarily large. [C++ verification](sieve/audit_odd_radical.cpp) and [independent Python implementation](sieve/check_odd_radical.py) check the finite part. The arithmetic reduction relies on the linked drafts.

![The end and midpoint comparisons at 45.](sieve/odd-radical.svg)

**Bounding the inverse-slope symmetry.** A [polynomial argument and a Kloosterman sum](sieve/reflection-bound.md) show that for any fixed number of distinct odd index primes, the reflection equations can hold at only finitely many odd radicals. A [second counting argument](sieve/singleton-note.md) treats a large prime occurring once. These are steps in the proof. They assume the earlier cutoff conclusion and do not address returning primes. [Numerical checks](sieve/audit_reflection_bound.py) and [counting examples](sieve/check_singleton.py) illustrate the arguments.

![A shift by ten at index 315.](sieve/reflection-bound.svg)

![Comparing residue classes in a single interval.](sieve/singleton-note.svg)

**Arbitrary exponents with one large prime.** For nonzero coprime $P,Q$ with $Q\equiv2\bmod4$, write $N$ odd, $q$ its largest prime and $M$ the product of the other distinct primes. The [combined proof draft](sieve/sign-extension.md) treats $N,2N$ above 30 when $q>M$ and a power of two is $-1$ modulo the odd part of $q-1$. When all odd primes repeat the size inequality is unnecessary. See the [prefix argument](sieve/sign-fibers.md) and the alternative [returning-prime descent](sieve/return-turn.md). The [algebra](sieve/audit_sign_extension.py), [endpoints](sieve/audit_sign_fibers.py) and [descent](sieve/audit_return_turn.py) have illustrative checks. These drafts await independent mathematical review.

![The extra sign retained by a quadratic extension.](sieve/sign-extension.svg)

![Two endpoints change the projected sign.](sieve/sign-fibers.svg)

![Descent to a smaller pair of integers.](sieve/return-turn.svg)

**A test using both signs.** The [oriented sign calculation](sieve/oriented.md) gives a necessary overlap condition independent of the order of two. At 29 an artificial vector passes the projected tests while the actual list of signs reveals an obstruction. The [finite check](sieve/audit_oriented.py) covers 1,660 pairs. [Lean](sieve/CyclicSigns.lean) verifies the earlier cyclic projection implication under its stated power-of-two hypothesis. [Verification log](sieve/cyclic-signs-lean.txt).

![Two lifts at 29 that become identical after projection.](sieve/oriented.svg)

**Lucas sequences · Six indices and a uniform restriction on returns**

A witness first divides $U_n$ at that index, avoids the discriminant, and occurs to odd order. These are proof drafts for coprime nonzero integer coefficients with distinct roots and nontorsion root ratio. Ian Doxsee used Astra 6.3 extensively. The arithmetic proofs await independent review.

* The [index-28 argument](sieve/twenty-eight.md) and [second rank calculation](sieve/descent28.md) would cover $2^u7^v$ for every $u\ge2,v\ge1$ with either sign of the discriminant. This includes 56. [Lean](sieve/SixIndices.lean) checks that assuming this and the five previous universal index claims leaves the [sampled squarefree problem and 22 extra tests](sieve/sample-coverage.md#update-with-a-sixth-proposed-universal-index).

![Eleven possibilities on the genus-two curve shrink to the three centers](sieve/twenty-eight.svg)

* For complex roots suppose $q$ first appears at $H$ whose odd part is at least five, with $q$ outside the discriminant. [Splitting a period](sieve/split-period.md) shows that a failure at any $Hq^b$, $b\ge1$, would require the codimension of the sine signature space to grow at least on the scale of $(\log q)^{1/7}$. For bounded deficiency this gives an eventual result uniform in the first index and the coefficients.

![The shift between shorter periods cannot align with the grid](sieve/split-period.svg)

* [Comparing the first changes](sieve/short-jump.md) allows even sets of signature positions. At $q=8831$ no triple works, yet the pair $2,3$ suffices for a return from $H=69$.

![The faster copy reaches its first change ahead of the other copy](sieve/short-jump.svg)

* [FullReturn.lean](sieve/FullReturn.lean) checks how the [full-rank argument](sieve/period-switch.md#what-lean-now-covers) works given the order, rank and arithmetic inputs. The projection by Hilbert reciprocity remains to be formalized.

![Arithmetic inputs to the Lean proof](sieve/full-return.svg)

**Lucas sequences · When the angle drops out**

For the recurrence $U_{i+2}=PU_{i+1}-QU_i$, a witness is a prime outside the discriminant that first appears at the specified index to odd order. The following are research drafts for coprime nonzero integer coefficients with complex roots and nontorsion root ratio. Ian Doxsee used Astra 6.3 extensively. Independent mathematical review is pending.

* Suppose an odd prime $q$ outside the discriminant first appears at $H$ with odd part at least five. The [period argument](sieve/period-switch.md) gives witnesses at **all $Hq^b$, $b\ge1$**, if the sine units at $q$ have full signature rank. There are also tests with missing signatures. For $q=46489$ this removes the old angle restriction completely. The [Lean parity proof](sieve/PeriodSwitch.lean) and [conditional multiplier proof](sieve/TwoMultipliers.lean) cover finite steps. Reciprocity remains a paper argument.

![Twenty signs for the return from 5 to 205](sieve/period-switch.svg)

* The [short signature test](sieve/period-switch.md#4-three-positions-can-replace-full-rank) also works at some primes with missing signatures. At $q=14281$ a single indicator supported on $1,2,6$ suffices for every return from $H=357$.

![Three binary remainders add to zero](sieve/short-signatures.svg)

* [Translated intervals](sieve/offset-grid.md) remove the angular radius for sufficiently large retained conductors under a simultaneous congruence, including cases without an old prime. The normalization and nonconstant word requirements matter.

![Two translated intervals have four surviving endpoints](sieve/offset-grid.svg)

* Without a signature test, [successive samples](sieve/digit-spacing.md) constrain the leading digits of a hypothetical failure to one common set. The bound concerns continuous angles. It does not exclude an individual sequence.

![An isolated exponent can cancel against a given partner at just one start in this example](sieve/digit-spacing.svg)

* The [smooth-number argument](sieve/smooth-twist.md) removes the exceptional set of primes for a narrower coefficient range. At fixed $H$ the exponent threshold for the small ratio drops from $1/4$ to $1/(4\sqrt e)$.

![How two residues are compared in one progression](sieve/smooth-twist.svg)

**Lucas sequences · A small exceptional set for varying coefficients**

Suppose $q$ first divides a nondegenerate coprime Lucas sequence at $H$, outside the discriminant. The [multiplier sieve](sieve/multiplier-sieve.md) combines the angular test below with Heath-Brown’s quadratic large sieve. Take nonreal roots, odd part of $H$ at least five, $H\le B=o(\log X/\log\log X)$ and $|P|\le q^{(1-\eta)/\varphi(H)}$ for fixed $0<\eta<1$. Apart from at most $X^{o(1)}$ primes $q$ between $X$ and $2X$, **every** such sequence has a witness at every $Hq^b$, $b\ge1$. The exceptional set is shared across the allowed coefficients. This is a proof draft about varying sequences and gives no eventual bound for a fixed sequence. Ian Doxsee used Astra 6.3 extensively.

![Four equal characters force all six pair products to be squares](sieve/multiplier-sieve.svg)

**Lucas sequences · Keeping prime powers and testing returning primes**

For coprime nonzero $P,Q$ with nontorsion root ratio, take $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ arriving for the first time with odd valuation. These are proof drafts for independent review. Ian Doxsee used Astra 6.3 extensively.

* **Two integers settle infinitely many indices.** For $P=1$ and positive $Q$ in [six explicit classes](sieve/two-multipliers.md), the prime 46489 first appears at 13. Comparing $-12$ and $-38$ then gives a witness at every $13\cdot46489^b$, $b\ge1$. This illustrates a criterion valid for arbitrary coefficient parities.

![Two multipliers with opposite characters give identical interval counts](sieve/two-multipliers.svg)

* **What small-prime tests can see.** [Shorter neighbor moduli](sieve/neighbor-compression.md) use repeated factors before testing a candidate old prime. They extend four tests across coefficient parities and both root types, and give three extra tests when the first index is a multiple of 72. For each fixed first index with an odd prime factor, a positive proportion of candidate primes still survive even the extended tests. [Fourteen Lean declarations](sieve/auxiliary-lean.txt) check [local implications](sieve/neighbor-compression.md#what-lean-checks).

![Reducing the two neighbor moduli for 19 and 31](sieve/neighbor-compression.svg)

* **Change the angle by retaining powers.** For nonreal roots [the five-interval proof](sieve/power-centers.md) allows odd conductors $D=Mq^b$ containing every odd prime of the index. It requires $M\ge5$ and $4\mid Q^t$ for even $Q$ at the chosen stride $t$. With a bounded number of primes and sufficiently large $D$, the exponent in the interval radius rises from $3/4$ to $5/6$ for $b\ge2$ and $7/8$ for $b\ge3$. Exact matches of the two interval words require separate treatment unless a return is known. There is also a finite test for known returns without a support bound.

![Four comparisons cancel the effects of the extra boundary](sieve/power-centers.svg)

* **Why more centers are difficult.** [An obstruction for short unit signatures](sieve/farey-obstruction.md) quantifies why one cannot simply isolate an arbitrary rational threshold by the previous method. This leaves open comparisons using several boundaries together.

![A signature that jumps at one fifth also jumps at two fifths](sieve/farey-obstruction.svg)

**Lucas sequences · Five intervals and a direct residue test**

Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness first divides the sequence at the index in question, avoids the discriminant and occurs to odd order. Write $m=Mq$ for the product of the distinct odd primes in the index, with $q$ the largest. These are proof drafts for review, developed with extensive use of Astra 6.3.

* **No cutoff calculation.** When at least two odd primes occur and each occurs at least twice, [four small primes](sieve/return-filter.md) give a witness unless $q$ lies in 60 of 1920 reduced classes modulo 9240. This counts classes only. Both real and nonreal roots are allowed.

![How four successive residue tests leave 60 classes](sieve/return-filter.svg)

* **Allow individual primes to occur once.** For nonreal roots take $M\ge5$, exclude the indices $m,2m,4m$, and bound the number of distinct primes. For sufficiently large $m$ a witness exists if the [folded cutoff](sieve/separated-signs.md#2-a-short-sum-of-interval-indicators) lies within $10^{-6}m^{3/4}$ of any of $0,m/6,m/4,m/3,m/2$. Outside the same 60 classes the radius grows to $m^{1-\varepsilon}$ for each fixed $0<\varepsilon<1$. See [the fraction argument and combined statement](sieve/opposite-fraction.md) and [the three interior comparisons](sieve/shifted-centers.md). Arbitrary positive exponents are allowed subject to the exclusions. The gaps still leave most cutoffs untreated asymptotically.

![Opposite parity for two multipliers in one class](sieve/opposite-fraction.svg)

![How a shift changes the number of hits near one third](sieve/shifted-centers.svg)

* [A limit on the earlier lifting strategy](sieve/barrier.md) explains why cancelling one position at a time can still require very large multipliers. [Eight checked Lean lemmas](sieve/opposite-fraction-lean.txt) cover the new fraction and its size obstruction. The distribution estimates and Lucas deductions remain paper arguments.

![Three rows reproduce division by every small odd part](sieve/barrier.svg)

**Lucas sequences · A larger gap at the half endpoint**

The first three results constrain a possible missing witness in the [returning-prime case](sieve/inertia-overlap.md). Take nonreal roots, $Q\equiv2\bmod4$, odd radical $m=Mq$ with largest prime $q$ and $M\ge5$, and an index outside $m,2m,4m$. The old prime $q$ occurs to odd order in the cyclotomic factor. The distance of the folded cutoff $K$ from the last position is $(X+1)/2$ where $X=m-2K-2$. These are **proof drafts for review**. Ian Doxsee used Astra 6.3 extensively.

* [A prime beyond the list](sieve/rough-lift.md) replaces a long search through powers of two. For $m=pq$ the bound on $X$ improves from the square-root scale for comparable primes to $X>m^{2/3-\eta}$ for every fixed $\eta>0$ and sufficiently large $m$, with no relative size restriction on the primes. Combined with the earlier even-valuation result, this gives a witness near either endpoint without testing the old valuation. For more primes the new bound depends on the smallest one. The interior remains open.

![Why the odd list through nine admits a multiplier of thirty-four](sieve/rough-lift.svg)

* [Consecutive comparisons](sieve/adjacent-counts.md) push the second cutoff away from both ends even when small prime factors stay fixed. In the exponent $-C/\log\log M$ the old $C=10$ becomes any $C>\log 2$. This assumes boundedly many distinct primes and $X\le m^{1-\varepsilon}$. The same note shows why choosing a fixed menu of comparisons from the denominator alone can fail.

![Matching neighboring common factors at modulus 435](sieve/adjacent-counts.svg)

* [At both quarters](sieve/projected-quarters.md) we can now allow every fixed prime at once under the same size and support hypotheses. The proof tracks the shifts contributed by their divisors.

![Removing the fixed factors three and five together](sieve/projected-quarters.svg)

* [A different case with both coefficients odd](sieve/even-collision.md) gives witnesses at $N=p^a q^b$ and $2N$ under the linked size, inversion and digit conditions. When inversion holds modulo the whole odd part, the extra exclusion for a square root of minus one is gone. The direction of a crossing recovers information lost by adding the two positions.

![Multiplication by 17 interchanges the magnitudes eight and nine modulo 29](sieve/even-collision.svg)

[Run the ten Lean checks](sieve/verify_rough_lift.sh) or [inspect their axiom report](sieve/rough-lift-lean.txt). They verify selected steps. The full analytic and arithmetic arguments still require review.

**Lean verification of the two-thirds argument.** The [proof guide](sieve/lift-theorem.md) separates the finite fold from the asymptotic estimates. Lean checks every step of the shared-prime descent and proves [periodicity of the strict count](sieve/LiftTheorem.lean) under a finite comparison law and size conditions. The [endpoint deduction](sieve/EndpointGap.lean) uses the project's actual Lucas witness definition and five explicit paper inputs. [Reproduce the checks](sieve/verify_lift_theorem.sh) or [read the axiom report](sieve/lift-theorem-lean.txt).

![Folding a pair whose entries share the prime seventeen](sieve/lift-theorem.svg)

**Lucas sequences · Denominators that grow with the index**

These four proof drafts concern complex roots. Ian Doxsee used Astra 6.3 extensively. [Fourteen Lean checks](sieve/moving-lifts-lean.txt) cover selected steps. Use the [runner](sieve/verify_moving_lifts.sh) to reproduce them. The full arguments still need independent review.

* [Moving rational cutoffs](sieve/moving-lifts.md). In the returning-prime case with the stated growth conditions, the near-half exclusion now holds simultaneously through denominator $c\log_2\log m$ for each fixed $0<c<2$ and for certain families up to $m^\delta$. Multiplying a denominator by two leaves the bound on possible boundary visits unchanged. Other growing odd parts remain open.

![The allowed starting slopes leave only one candidate step for denominator 28](sieve/moving-lifts.svg)

* [Keeping the direction of each crossing](sieve/directed-lists.md) replaces an arbitrary fixed exponent loss at both lower endpoints by $10/\log\log M$ for sufficiently large $M$ with the specified prime factors. [Combining both arguments](sieve/moving-lifts.md#6-combining-the-two-restrictions) restricts the numerator and denominator of any surviving approximation.

![Only the point at 13 crosses the first multiple](sieve/directed-lists.svg)

* [Projection past a small prime](sieve/projected-thirds.md) removes the growth condition on individual prime factors for the two centers $1/3,2/3$, including when three divides the radical. A bound on the number of prime factors remains.

![Two lifts recover the effect of a missing multiplier](sieve/projected-thirds.svg)

* [Excluding the other reference](sieve/wrong-anchors.md) for odd coefficients and two nonreturning primes rules out three misplaced cutoffs without inversion. The separate witness criterion retains inversion at one prime and reduces the separation exclusions from at most $10l$ to at most $2l$ residues under a larger size bound.

![One extra hit at a displaced sixth](sieve/wrong-anchors.svg)

**Lucas sequences · What changed at the endpoints**

These four proof drafts concern complex roots. Ian Doxsee used Astra 6.3 extensively. [Six Lean results](sieve/folded-lifts-lean.txt) check local steps. The analytic estimates and arithmetic reductions still need independent review.

* [Rational cutoffs](sieve/rational-lifts.md). For two odd index primes in the returning case with $Q\equiv2\bmod4$, the near-half exclusion expands from the single interior center $1/2$ to **every fixed rational** in the normalized lower coordinate. The threshold depends on the rational.

![Two lifted counts and a constant recover the first sixth](sieve/rational-lifts.svg)

* [Composite moduli](sieve/filtered-descent.md). With odd radical $m=Mq$ and $q$ the largest prime, the rational approximation and exclusion arguments extend from prime $M$ to composite $M$ whose prime factors are all at least $m^\kappa$ for fixed $\kappa>0$. Fixed small prime factors and growing denominators remain open.

![Odd multipliers with a common divisor repeat the same distance](sieve/filtered-descent.svg)

* [Three inversions](sieve/three-inversions.md). When both the directed interval and its complement have at least two positions, the lower bound on the smaller margin improves from $p^{1/6-\varepsilon}$ to $p^{1-\varepsilon}$ for sufficiently large $p$.

![Three inversion pairs isolate two boundary crossings](sieve/three-inversions.svg)

* [Twin primes](sieve/twin-anchor.md). The earlier separation test excluded every twin pair. For odd coefficients, a modular inversion and size condition at **either** prime now suffice for witnesses at $pq,2pq$ when $pq>4\pi Q$ and the twins are sufficiently large. Repeated factors require an additional test.

![Two exceptional positions at the other prime reveal the wrong cutoff](sieve/twin-anchor.svg)

**Lucas sequences near the half endpoint.** Four research drafts, prepared with extensive use of Astra 6.3, exploit symmetries of interval counts. [Five Lean results](sieve/odd-descent-lean.txt) cover selected steps. The arithmetic and asymptotic proofs still need review.

* [A complementary triangle](sieve/odd-triangle.md) rules out a cutoff near one half together with a smaller cutoff near one quarter in the stated returning-prime regime.

![The paired distances straddle the midpoint at all three vertices](sieve/odd-triangle.svg)

* [A Euclidean algorithm for overlaps](sieve/odd-descent.md) forces any remaining failure near one half with two odd index primes into small neighborhoods of rationals with odd numerator.

![Swap the entries and fold by twice the denominator until one entry is zero](sieve/odd-descent.svg)

* [Projection at one index prime](sieve/smaller-anchor.md) avoids signature calculations for qualifying odd-coefficient sequences. A modular condition at the chosen prime, separation and size restrictions remain. The argument extends to growing numbers of primes under extra hypotheses.

![Locating a block and then determining the exact cutoff](sieve/smaller-anchor.svg)

* [An inversion symmetry](sieve/directed-inverse.md) constrains both ends of an interval of directed ratios. In particular it excludes a zero margin whenever the interval and its complement both have at least two positions.

![Two multipliers linked by inversion give different count parities](sieve/directed-inverse.svg)

**Lucas sequences with two index primes and beyond.** These proof drafts, developed with extensive use of Astra 6.3, seek a prime outside the discriminant that divides a term to odd valuation at its first appearance. [Seven Lean checks](sieve/directed-gap-lean.txt) verify specific implications. The full proofs remain open to review.

* [Three overlaps](sieve/cross-gaps.md) cancel the smaller-modulus terms at a returning prime. The resulting lower bound for the cutoff allows arbitrarily many index primes. The bound is stronger when their number is bounded.

![Two equal counts cancel and force the third count to be even](sieve/cross-gaps.svg)

* [Directed ratios](sieve/directed-gap.md) preserve the orientation of the two smaller endpoints. For two index primes their separation must be at most one or large in terms of the smaller prime.

![An interval with one directed hit under multiplication by 27 modulo 43](sieve/directed-gap.svg)

* [A single copy of the larger prime](sieve/short-anchor.md) extends the odd-coefficient proof to products of two distinct primes under the stated hypotheses. Repeating only the smaller prime needs an additional condition.

![Seven products land in the reference progression](sieve/short-anchor.svg)

* [Rotating the reference intervals](sieve/anchor-rotations.md) replaces the larger-prime signature test in some cases with modular arithmetic on a smaller divisor. One nonidentity symmetry also suffices for sufficiently large primes under the stated exclusions.

![Two possible first exponents for each of the two reference intervals](sieve/anchor-rotations.svg)

**Lucas sequences and repeated primes.** Four proof drafts for review, developed with extensive use of Astra 6.3. A witness is a prime outside the discriminant dividing the term to odd valuation at its first appearance. [Eight Lean checks](sieve/overlap-descent-lean.txt) cover selected steps. The arithmetic arguments still require review.

* [Measuring both exponents at the larger prime](sieve/larger-digit.md) treats odd coefficients with complex roots, subject to the stated tests and size conditions. It handles every positive exponent at the smaller prime once the larger one occurs at least twice.

![A bound at the larger prime selects one of the candidate lifts](sieve/larger-digit.svg)

* [Recovering every overlap](sieve/lower-overlap.md) determines the full parity table from two shorter prefixes and a character when the largest prime returns to odd order.

![Counting each directed edge at its larger endpoint](sieve/lower-overlap.svg)

* [Five excluded neighborhoods](sieve/character-gaps.md) uses that character to rule out cutoffs near zero, one sixth, one quarter, one third and one half. The bound is uniform in the number of index primes in this returning case.

![Two multipliers with different characters send the three added positions inside the prefix](sieve/character-gaps.svg)

* [Two additive differences](sieve/two-differences.md) weakens the required symmetry bound for a growing number of index primes when the product of the other primes is comparable to the largest. A substantial symmetry assumption remains.

![Two orders of taking differences give the same array](sieve/two-differences.svg)

**Lucas sequences with unbounded exponents.** These are proof drafts for review, prepared with extensive use of Astra 6.3. Take nonzero coprime coefficients in $U_{j+2}=PU_{j+1}-QU_j$, starting at $0,1$. A witness is a prime outside $P^2-4Q$ first dividing the sequence to odd order at the indicated index, with no earlier occurrence.

For $Q\equiv2\bmod4$, the [determinant argument](sieve/rotation-determinant.md) gives a witness at every $2^c N$, $c\ge0$, with odd radical $\operatorname{rad}N=Mq$, $M>1$ and $q$ prime, when $(q-1)/t_q\ge 2r$ and $q>\max(200rM,(3M)^{r/(r-1)})$ for some integer $r\ge2$. The period $t_q$ is computed at $q$ alone. There is no cap on the number of primes in $M$. A [large minor](sieve/rotation-determinant.md#a-stronger-bound-from-a-large-minor) gives a further tradeoff.

![A rotated sequence of changes must fit in two short windows.](sieve/rotation-determinant.svg)

A [new overlap law](sieve/inertia-overlap.md) keeps track of a returning prime even without a signature test. It excludes ranges of possible cutoffs with arbitrarily many prime factors. [Lean](sieve/InertiaOverlap.lean) checks two counting steps. For $n=8Mq$ with $M$ odd squarefree, [two further slopes](sieve/half-slopes.md) exclude more than half the possible remainders in the returning case when $3\nmid M$.

![Multipliers agreeing modulo five would need the same parity.](sieve/inertia-overlap.svg)

![The first interval excluded by two slopes, before reflection.](sieve/half-slopes.svg)

For **odd coefficients and complex roots** of nontorsion ratio, the [digit argument](sieve/anchor-digits.md) gives tests independent of exponent in the stated range. For example, the drafts give a witness at every $2^c29^a199^b>24\pi Q$ with $c\ge0$ and $a,b\ge1$.

![Two roundings determine how the next digit lifts.](sieve/anchor-digits.svg)

**Sampling at stride four.** These are proof drafts for independent review, developed with extensive use of Astra 6.3. Suppose $P,Q$ are coprime nonzero integers with $Q\equiv2\bmod4$. A witness first divides $U_n$ at this index, avoids $P^2-4Q$ and occurs to odd order. Both real and complex roots are allowed.

At $n=8m$, with $m=Mq$ odd squarefree and composite and $q$ its largest prime, the [two floors](sieve/aligned-slopes.md) and [level 24 argument](sieve/twenty-four.md) exclude both signs of a square. A [returning prime](sieve/returning-eight.md) could still obstruct a witness only if $q\equiv\pm1\bmod\operatorname{lcm}(16M,3)$. There is no limit on the number of primes in this test.

![At index 280 the upper and lower counts agree term by term.](sieve/aligned-slopes.svg)

![The two cutoff regions at a multiple of 24.](sieve/twenty-four.svg)

![Real signs control a cubic in the returning-prime argument.](sieve/returning-eight.svg)

The [finite reduction](sieve/returning-blocks.md) gives a witness for **all** larger primes $q$ if $1<M\le88$. In particular the drafts cover every $30<8m\le10^6$ for odd squarefree $m$. The reduction itself works at arbitrary fixed cofactors. Only the [floor comparison](sieve/AlignedSlopes.lean), [level 24 identities](sieve/Level24.lean) and [block identities](sieve/BlockSlope.lean) have been checked in Lean here.

![A whole period can be dropped without changing the test.](sieve/returning-blocks.svg)

**Other strides and prime counts.** At $9M,18M$ with $M>1$ squarefree and prime to six, [divisor counts](sieve/nines.md) give a witness when some prime in $M$ is $\pm1\bmod9$ and its largest prime $q$ is outside $\pm1\bmod(9M/q)$. For arbitrary exponents on any odd radical $Mq$, the [rotation argument](sieve/rotating-mask.md) suffices when $q>12M^2$, $M>1$ and $(q-1)/t_q\ge4$ for the signature period defined there.

![Pairing divisors modulo nine.](sieve/nines.svg)

![A period of the coprimality pattern detects a forbidden rotation.](sieve/rotating-mask.svg)

**Both coefficients odd and roots complex.** The [two-prime argument](sieve/anchored-powers.md) gives a witness for example at every $n=2^c19^a163^b>24\pi Q$ with $c\ge0$ and $a,b\ge1$, assuming a nontorsion root ratio. Other prime pairs require the stated size, congruence and sign hypotheses.

![Intervals beginning or ending at a third give different sets after multiplication.](sieve/anchored-powers.svg)

**A two-prime criterion with six residue classes left.** For $Q\equiv2\bmod4$ and each of the 7,760 primes $20000<p\le104976$, the [combined draft](sieve/two-prime-map.md#six-residue-classes-left-by-the-combined-test) gives a first prime divisor outside the discriminant to odd valuation at every $2^c p^a q^b$ with $a,b\ge1$, $c\ge0$, for larger primes $q$ outside $\pm1$ modulo **both** $8p$ and $12p$. Exactly six invertible classes modulo $24p$ lie outside this criterion. The proof uses [three crossings](sieve/aligned-neighbors.md) and [four and eight crossings](sieve/quarter-neighbors.md). A [finite residue calculation](sieve/quarter-sieve.md) handles six offsets near the quarter point. The larger prime has no upper bound.

![A three-step sum becomes a middle-third count.](sieve/aligned-neighbors.svg)

![Pairing odd positions at eight crossings.](sieve/quarter-neighbors.svg)

Both proofs use [a common boundary argument](sieve/boundary-rotation.md). Lean checks the [two reflections](sieve/TwoCenters.lean) used to separate the sign corrections.

![A largest point survives cancellation.](sieve/boundary-rotation.svg)

**When no signature bound is available.** The [endpoint grids](sieve/one-step.md) restrict the location of a hypothetical failure. The [divisor test](sieve/divisors.md) also settles the smaller-prime projection exception at 29. Lean checks its [final order argument](sieve/JumpExtreme.lean).

![Endpoint grids on the circle.](sieve/one-step.svg)

![A jump with no partner.](sieve/divisors.svg)

**Other complex-root sequences.** For even $P$ or $4\mid Q$, a [separate proof draft](sieve/zero-lifts.md) lifts the cutoff through repeated factors under explicit signature and size conditions. No signature test at $q$ is required when it occurs just once. None of these drafts has end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively.

![One crossing rules out the wrong lift.](sieve/zero-lifts.svg)

**An explicit lower threshold and no upper comparison.** For $Q\equiv2\bmod4$, $20000\le p<q$ prime and $q\not\equiv\pm1\bmod p$, the [common remainder draft](sieve/unbounded.md) treats every $2^c p^a q^b$ with $c\ge0$ and $a,b\ge1$. Only $p$ needs a [sign test](sieve/two-prime-map.md), waived for the 7,760 primes in $20000\le p\le104976$. Two Lean files check parts of the proof. The argument uses the fact that two small remainders must agree if their difference is divisible by a sufficiently large common factor.

![A chain of four denominators with large shared factors](sieve/unbounded.svg)

**More than two index primes.** The [growing-support draft](sieve/growing-overlap.md) uses a single tested prime, which can be smaller than the largest. It allows some coincidences between divisor residues. The hypotheses still require a sufficiently large radical, a bound on the number of distinct primes, and the stated residue and sign conditions.

![Two divisor residues coincide, but the final denominator still constrains the cutoff](sieve/growing-overlap.svg)

**Allowing the comparison exponent to grow.** In the [two-prime problem](sieve/two-prime-map.md) the earlier asymptotic bound allowed $q\le p^C$ for each fixed $C$. The [new proof draft](sieve/smooth.md) allows $C=10^{-4}\log\log p$ for all sufficiently large $p$, still assuming the smaller-prime test, $q\not\equiv\pm1\bmod p$ and $Q\equiv2\bmod4$. The gain is asymptotic. The threshold is far beyond practical examples.

![Lines with a common starting edge and two different ending edges](sieve/smooth.svg)

When the two steps coincide at $p$, [short orbit sums](sieve/short-orbit.md) give another sufficient condition for $q=2p\pm1$ and $q=4p\pm1$. A surviving segment would have to realize every ratio an even number of times. Lean checks two steps of the contradiction.

![A segment whose two extreme ratios have odd multiplicity](sieve/short-orbit.svg)

**Larger ranges for two index primes.** For $Q\equiv2\bmod4$, the [updated table](sieve/two-prime-map.md) includes an explicit range needing no sign test at either prime. The [six-symmetry argument and all-directions check](sieve/six-symmetries.md) explain the improvement. The example at 29 shows why four symmetries alone can mislead.

![A sign pattern at 29 that survives the sine tests](sieve/six-symmetries.svg)

The [neighbours of four times a prime](sieve/fourfold.md) cover $q=4p\pm1$ under the smaller-prime condition. A finite residue calculation reduces all sizes to two cases.

![Two clusters survive the first 27 tests](sieve/fourfold.svg)

A [complete strip of lattice points](sieve/full-strip.md) detects intervals that would have too many or too few hits in one residue class. This narrows the possible lengths for arbitrarily large $q$.

![One extra solution makes a count odd](sieve/full-strip.svg)

**Other odd prime factors allowed.** The [third and sixth argument](sieve/third-cutoff.md) excludes two more regions of possible cutoffs, including for moduli divisible by three. The number of distinct primes is bounded and the old valuation must be even. Lean checks the exact split and sign obstruction. These results are proof drafts.

![Doubling splits the upper sixth into two regions](sieve/third-cutoff.svg)

**A test at either index prime.** The [comparison table and proofs](sieve/two-prime-map.md) concern $Q\equiv2\bmod4$ and $n=2^c p^a q^b$, $5\le p<q$, $a,b\ge1$, $c\ge0$. With the sign test at $p$, the [two neighbours](sieve/twice-neighbors.md) finish every $q<3p$. For $q\not\equiv\pm1\bmod p$, the [single-line count](sieve/single-block.md) and [two-slope argument](sieve/clipped.md) work whenever $q<p^2$ or $150(\lfloor q/p^2\rfloor+1)<p$. All these are proof drafts for review.

![The two intervals at a neighbour of twice a prime.](sieve/twice-neighbors.svg)

![Five hits on one line.](sieve/single-block.svg)

![A second slope exposes an odd count.](sieve/clipped.svg)

**Any fixed power of the smaller prime.** Under the same smaller-prime test and residue exclusion, [counting with reciprocal phases](sieve/power-gap.md) allows $q\le p^C$ for any fixed $C>1$ once $p$ is sufficiently large depending on $C$. The [quarter cutoff](sieve/rational-centers.md) uses the counting argument with more than two primes, assuming even valuation at the possible returning prime. The table lists precisely which parts Lean checks.

![Two small multipliers with different overlap parity.](sieve/power-gap.svg)

![An interval at one quarter becomes a short progression.](sieve/rational-centers.svg)

**Comparable primes without a sign test at the larger prime.** For $Q\equiv2\bmod4$ and primes $5\le p<q<3p$ with $q\ne2p\pm1$, the [single-overlap proof draft](sieve/comparable.md) needs a sign test at $p$ alone. It allows all positive exponents on both primes and any power of two. The last step counts one overlap where reciprocity would require even parity.

![One of two candidates survives at 11 and 29.](sieve/comparable.svg)

**Sampling when the largest prime need not dominate.** For $Q\equiv2\bmod4$ the [uniform proof draft](sieve/separated-signs.md) handles both root types and every exponent pattern on sufficiently large odd radicals with a fixed number of primes, under a shared power-of-two congruence after removing bounded factors. The [interval proof](sieve/separated-grid.md) moves just the largest prime coordinate. [Lean](sieve/GridParity.lean) checks simultaneous approximation and the last counting step. The example uses three primes of 71, 153 and 188 digits.

![Choosing a residue to prevent cancellation at the other boundary.](sieve/separated-grid.svg)

**Two unbounded index primes.** Two additional arguments handle specific families above the finite cutoff. The [row comparison](sieve/vandermonde-rows.md) keeps the smaller prime coordinate to detect a change that could disappear on summing all rows. The [order-three calculation](sieve/cubic-collision.md) resolves certain collisions between the two interval steps. Each has explicit modular hypotheses.

![Two frequencies on a block of consecutive rows.](sieve/vandermonde-rows.svg)

![The interval lengths left by an order-three rotation.](sieve/cubic-collision.svg)

**Which index primes can be retained together?** The [fixed-conductor test](sieve/prescribed-support.md) loses fewer classes at modulus 49. Its [extension to odd prime powers](sieve/faithful-lift.md) loses just four unit classes at $61^2$ before a separate check for old factors. These results vary one recurrence coefficient and give a prime set depending on the sequence. [Lean](sieve/CharacterTransfer.lean) verifies the finite differences of one character.

![Newly admitted classes at modulus 49.](sieve/prescribed-support.svg)

![Comparing the first filter at modulus 3721.](sieve/faithful-lift.svg)

**Which squarefree result would finish the proof?** The [eight-support reduction](sieve/sample-coverage.md) in Lean shows why, for $Q\equiv2\bmod4$, the earlier small-radical draft covers all 28 additional tests under sampling. For arbitrary admissible coefficients, the five universal drafts would leave 23 such tests alongside squarefree indices.

![Eight families for the additional indices.](sieve/sample-coverage.svg)

**Four further index calculations.** At [32](sieve/thirty-two.md) and [40 and 60](sieve/forty-sixty.md), the sampled slope has to be a negative rational square. At [48](sieve/forty-eight.md), two curves give incompatible congruences. These proof drafts allow both discriminant signs. The [checks at 32](sieve/independent-32.md) and [40 and 60](sieve/independent-4060.md) recompute the finite certificates. Lean verifies the [numerator invariant](sieve/Numerator48.lean) from explicit arithmetic inputs.

![The final residue test at 32.](sieve/thirty-two.svg)

![The new residue tests at 40 and 60.](sieve/forty-sixty.svg)

![Two conflicting tests of one numerator.](sieve/forty-eight.svg)

**Squarefree indices under sampling.** The [Lean reduction](sieve/sample-boundary.md) works for one fixed sequence, even when sampling changes the coefficient class. The [quarter-interval proof draft](sieve/sampled-quarter.md) covers every $2^c p^a q^b>30$ with odd primes $p<q\le104976$ and nonnegative exponents when $Q\equiv2\bmod4$, for either sign of the discriminant. Lean checks parts of the interval argument.

![The same index can reduce to 54 or 36.](sieve/sample-boundary.svg)

![Odd positions and quarter intervals.](sieve/sampled-quarter.svg)

**One of the 28 additional indices.** The [proof draft at 36](sieve/thirty-six.md) uses two elliptic curves, 5-adic heights and a finite sieve for all admissible coefficients. Its [conditional Lean consequence](sieve/SampleBoundary.lean) covers every $2^a3^b$ with both exponents at least two. The arithmetic proof needs independent review.

![The sieve leaves three classes.](sieve/thirty-six.svg)

**Testing a new factor against older primes.** The [trace-polynomial calculation](sieve/trace-transfer.md) gives sufficient conditions at $Hq^b$ for all positive $b$ with any coefficient parity and either root type. Here four primes certify every exponent at $75\cdot677^b$ for $P=2,Q=5$.

![The signs of 677 miss all four rows.](sieve/trace-transfer.svg)

**Keeping both signs under sampling.** For $Q\equiv2\bmod4$, [the full sign calculation](sieve/full-quarter.md) extends several unbounded families to every exponent on two, including some products of three and four odd primes with unrestricted positive exponents. Its [single-prime test](sieve/singleton-spectrum.md) can lose information, as the example at 17 shows.

![Two parity counts disagree.](sieve/full-quarter.svg)

![The two weight thresholds at 17.](sieve/singleton-spectrum.svg)

**Toward removing the bound on the larger prime.** The [interval argument](sieve/interval-rank.md) and [sharper covering proof](sieve/rank-cover.md) show that a nonconstant sum of a fixed number of binary intervals modulo $q$ needs rank at least a constant times $\sqrt q$ under multiplicative shifts. The missing step for the Lucas application is a sufficiently small upper bound on the dimension allowed by the sign equations.

![Four rows with unique coordinates.](sieve/interval-rank.svg)

![A basis must cover the union.](sieve/rank-cover.svg)

**Two odd primes, every positive exponent.** For $Q\equiv2\bmod4$, the [sparse difference draft](sieve/sparse-steps.md) covers $p^a q^b$ and $2p^a q^b$ above 30 for every odd prime pair $p<q\le104976$. It also gives a period criterion with no size cap. The finite check concerns the signs shared by all exponents.

![Counting partners on different lines.](sieve/sparse-steps.svg)

**Three comparable primes.** [Descent through the divisors](sieve/endpoint-descent.md) gives a second way to handle overlapping endpoints. For $Q\equiv2\bmod4$ one example is $65003^a65011^b65537^c$ and twice that index for all positive exponents. The general criterion retains restrictions on the largest prime and on coincidences among residue classes.

![Incompatible intervals at two prime divisors.](sieve/endpoint-descent.svg)

**More Lucas sign tests, proof drafts.** For $Q\equiv2\bmod4$, [short rotations](sieve/small-rotation.md) weaken the condition on powers of two. For example every smaller odd prime works with $q=26874031$ at $p^a q^b$ and twice that index, for arbitrary positive exponents.

![Three rotations.](sieve/small-rotation.svg)

[Counting overlapping endpoints](sieve/overlap-groups.md) allows the largest prime to be smaller than the product of the others under a quotient size condition. [Comparing translated residue classes](sieve/translated-polynomial.md) completes a four-prime example for all exponents.

![Counting orbits.](sieve/overlap-groups.svg)

![Translating a residue class.](sieve/translated-polynomial.svg)

[Complex roots for other coefficients](sieve/coefficient-signs.md) gives necessary angle bounds for failure with even $P$, $4\mid Q$, or both coefficients odd. These require a congruence and a sufficiently large prime power relative to the other primes.

![Comparing blocks after translation.](sieve/coefficient-signs.svg)

**Lehmer sequences.** The [extension beyond Lucas sequences](sieve/lehmer-support.md) gives the same density-one conclusion for prime sets. A stronger bound on multiples still needs extra hypotheses. The example below shows where one proof loses the information it needs.

![Splitting both places in a larger field can reduce a positive height gap to zero.](sieve/lehmer-support.svg)

**Back to domino widths.** The [Pell application](sieve/support-domino.md) asks when every width generated by one set of primes has an irreducible Stanley polynomial. For odd $n>1$ with $\operatorname{rad}(n)\le10^6$, the draft and a finite calculation give irreducibility at width $n-1$ exactly when $7$ does not divide $n$. The exponents are unbounded. This concerns the explicit denominator before cancellation.

![All widths from powers of 3 and 5 pass. Adjoining 7 gives a failing width.](sieve/support-domino.svg)

**A second argument for exponents at least two.** Fix any coprime nondegenerate Lucas sequence, real or complex. [A new proof draft](sieve/supports.md) gives a witness for every index built from a given set of primes with all exponents at least two, apart from a density-zero set of prime sets ordered by their product. A single unsuccessful exponent choice counts against the entire set.

![One qualifying support covers an entire grid of exponents.](sieve/supports.svg)

The [cyclic-field proof](sieve/aligned.md) gives a positive proportion of moving primes for **every** real-root sequence at prime squares. It splits the cyclotomic factor and matches signs between two pieces at a time. Both proofs await independent external review.

![Aligning one column forces some pair of rows to agree on more than half the weight.](sieve/aligned.svg)

**Squareful indices.** A [coefficient density argument](sieve/coefficient-density.md) gives witnesses at every sufficiently large squareful index for almost every real-root sequence in the boxes $|P|\le B$, $|Q|\le B^2$. The threshold may depend on the sequence. For complex roots an old prime can still intervene.

![A divisor near the square root forces two large primes into restricted ranges.](sieve/coefficient-density.svg)

For individual sequences, a [determinant identity](sieve/normal.md) gives exact Padé approximations to every order when the linear coefficient under the square root is odd and the constant is one.

![Only one choice of rows has the lowest valuation.](sieve/normal.svg)

A [second proof in Lean](sieve/normal-lean.md) reduces the determinant to Pascal’s triangle. It extends the formula to rational powers under an explicit prime condition. The formalization covers the approximations and their coefficient bounds. The height arguments applying them to Lucas sequences remain on paper.

![Row subtraction in the scaled matrix recovers the determinant modulo two.](sieve/normal-lean.svg)

The [two-ended argument](sieve/reciprocal.md) applies to all sufficiently large squareful indices for $(P,Q)=(46,429)$ and $(18,5)$ among other real examples. It bounds the possible failures among squareful indices up to $X$ by $O_{P,Q}(X^{3/10})$ for complex roots with $Q$ a prime power.

![Matching the signs at both ends for roots 33 and 13.](sieve/reciprocal.svg)

The [complex-root Padé argument](sieve/complex-pade.md) covers the same range except for specified returns of the largest prime. Among cube-full indices through $X$, the draft bounds possible failures by $O(X^{4/21})$, compared with at least $\lfloor X^{1/3}\rfloor$ cubes.

![Weights of the two prime powers in 36.](sieve/complex-pade.svg)

The [quarter-turn proof](sieve/old-turn.md) rules out some of those returns by a condition on the largest prime alone.

![A square lattice relates additive and multiplicative symmetries of the signs.](sieve/old-turn.svg)

For cube-full indices, the [lower-level argument](sieve/small-orbits.md) only requires that some power of two be $-1$ modulo the odd part of $q-1$, where $q$ is the largest prime. It also allows some further exceptions to this order test by grouping several positions.

![Two short shifts isolate one of three positions.](sieve/small-orbits.svg)

The [extension to growing orbits](sieve/growing-orbits.md) gives a quantitative test. It also explains why 751 returning from index 125 forces a new prime of odd valuation at every $125\cdot751^a$ with $a\ge2$ under the complex-root hypotheses.

![No two rows in the test at 751 are exact opposites.](sieve/growing-orbits.svg)

For complex roots with $Q\not\equiv2\pmod4$, a large failure requires [at least a constant times $\varphi(n)/\sqrt n$ independent missing unit sign patterns](sieve/first-jumps.md). A separate [test with a growing number of negative signs](sieve/growing-signs.md) allows up to $c\log n/\log\log n$ negatives for sufficiently small sequence-dependent $c$. For $Q\equiv2\pmod4$ these tests concern simultaneous failures of two distinct normalized sequences.

![First jumps give independent sign patterns.](sieve/first-jumps.svg)

![One step changes exactly one sign.](sieve/growing-signs.svg)

At [prime squares and twice prime squares](sieve/square-index.md), a second Padé argument gives eventual witnesses for real sequences meeting a divisor condition. This includes all sufficiently large $|P|$ at each fixed $Q$.

![The prime-square test compares the least guaranteed weight with three quarters.](sieve/square-index.svg)

[Lean verifies the two approximations](sieve/pade-lean.md) in the prime-square proof, including coefficient sizes and simultaneous local error bounds. The global argument remains on paper.

![At p equal to five the determinant has one nonzero term.](sieve/pade-lean.svg)

The [self-pairing argument](sieve/self-pairing.md) gives an alternative test for **all complex-root coefficient classes**. For example, take indices with a bounded number of prime factors. If some power of two is $-1$ modulo the odd part of the exponent of the unit group modulo sign, all sufficiently large such indices have witnesses. The power may vary with the index.

![Equal entries in opposite positions give a short parity relation.](sieve/self-pairing.svg)

[Lean checks the one-variable polynomial step](sieve/star-lean.md). The proof for several cyclic factors and the application to Lucas sequences are on paper.

![The first nonzero term in a truncated polynomial controls its product.](sieve/star-lean.svg)

For $Q\equiv2\pmod4$ and complex roots, let $p$ be the least repeated prime of $n$. A unit with a bounded positive number of negative signs at $n/p$ suffices for eventual witnesses. The [moving interval proof](sieve/moving-cutoffs.md) treats a cutoff that changes with $p$. It uses a different argument at fixed repeated primes.

![One jump survives cancellation in a sum of translated intervals.](sieve/moving-cutoffs.svg)

The [reflected-grid proof](sieve/reflected-grids.md) excludes the remaining cutoffs. It bounds how often a long string of bits can have two different continuations.

![A short binary word illustrating the entropy bound.](sieve/reflected-grids.svg)

The [quantitative version](sieve/growing-cutoffs.md) allows the number of negative signs at $m=n/p$ to grow as $c\sqrt{\log m/\log\log m}$ for sufficiently small $c$.

![One progression isolates a single change of sign.](sieve/growing-cutoffs.svg)

The [character refinement](sieve/partial-characters.md) restricts the rank calculation to certain components of the unit signs.

![One leading term yields 21 independent products in a space of dimension 32.](sieve/partial-characters.svg)

The [interval argument](sieve/sparse-signatures.md) gives another sufficient condition for complex roots. If $Q\not\equiv2\pmod4$ and a unit in the real cyclotomic field has between 1 and a fixed number of negative conjugates, all sufficiently large such indices have witnesses. When $Q\equiv2\pmod4$, two different normalized sequences cannot keep failing together on these indices.

![A jump in interval parity survives at an irrational boundary.](sieve/sparse-signatures.svg)

The [signature survey](sieve/sign-distance.md) found a unit with at most four negative signs at all 980 products of two distinct odd primes through 5000. A larger example with twelve primes needs at least sixteen within the tested family of units. It does not contradict the Lucas conjecture.

![Four independent parity constraints force at least sixteen marked positions.](sieve/sign-distance.svg)

The first result uses the [third](sieve/thirds.md) and [sixth](sieve/sixths.md) intervals, [digit recovery](sieve/lifted-digits.md) and [base two](sieve/two-base.md). At the boundary $U_{13}(1,2)=-1$.

![The prime-power threshold is strict.](sieve/linear.svg)

At a doubled index the angle can land in either of two halves. A second comparison rules out the wrong half. The [Lean check of the doubling obstruction](sieve/dyadic-lean.md) handles both cutoffs for all primes at least seven using [transposition](sieve/PrefixTranspose.lean). The arithmetic descent remains a paper argument.

![Two tests for distinguishing an interval under doubling.](sieve/dyadic-lean.svg)

![Doubling and comparing the two halves at 28.](sieve/mixed-binary.svg)

[Lean also checks a filtered doubling test](sieve/dyadic-sieve.md) with extra primes satisfying explicit orbit conditions. The paper argument excludes a wrong cutoff under those conditions. The preceding reduction to two cutoffs remains open in that generality.

![Filtering out further primes can preserve or erase the test.](sieve/dyadic-sieve.svg)

At $4p$ for $Q\equiv2\pmod4$ a single unit suffices.

![The Lucas factor and the test unit have disjoint negative signs in the middle case.](sieve/four-prime.svg)

The general large-exponent proof keeps the cofactor in [the character calculation](sieve/cofactor-derivation.md) and [rules out cancellation between rows](sieve/weighted-chain.md).

![The allowed cofactor grows with the power of three.](sieve/large-layer.svg)

For a changing odd part the [sign test](sieve/moving.md) looks for a short relation. In a search over 980 products of two distinct odd primes through 5000, 952 passed at weight at most four. This is a count of sufficient tests, not a density theorem or a check of the Lucas claim at those small indices.

![Four positions for the odd part 91.](sieve/moving.svg)

[One circular unit and its translates](sieve/relative.md) decide a relative rank condition. [Finite primes](sieve/auxiliary.md) can give information when the real signs fall short.

![A comparison of the two ranks at conductor 252.](sieve/relative.svg)

![An extra finite prime at conductor 29.](sieve/auxiliary.svg)

[Lean verifies the finite group actions](sieve/fixed-actions.md). The arithmetic deductions above remain on paper.

![An odd-order linear map on seven nonzero vectors.](sieve/fixed-actions.svg)

**Lucas sequences · Arbitrary exponents on a fixed set of primes**

The [earlier Faltings argument](../smooth/smooth.md) gives a threshold uniform over coefficients for each fixed finite support. The [alternative proof](sieve/fixed-primes.md) uses symmetries that also help when the support varies. The [height argument](sieve/free-prime.md) already handles fixed multiples of a growing prime. [Granville’s question](https://arxiv.org/abs/1212.6306) asks for one eventual threshold per sequence over **all** indices. It remains open here.

![Bounding the odd exponents first leaves a single tower at two.](sieve/fixed-primes.svg)

The [square-class argument](sieve/class-growth.md) explains why a failure forces many independent unramified extensions.

![Four conjugate factors would form a square.](sieve/class-growth.svg)

For complex roots [inverse powers of two](sieve/dyadic.md) test the signs directly at prime conductors. The earlier [angle ranges](sieve/sectors.md) were sufficient conditions before the full prime-power argument above.

![Two parity changes modulo 29.](sieve/dyadic.svg)

![Sufficient angle ranges for both indices.](sieve/sectors.svg)

The [orbit argument](sieve/orbit-mask.md) trades a sign rank condition for a size condition. The [rotation argument](sieve/central.md) removes the central exception in the two-level test.

![Orbit parity can miss two classes.](sieve/orbit-mask.svg)

![Two allowed positions rotate outside the set.](sieve/central.svg)

[Lean checks nine declarations](sieve/periodic-words.md) about the periodic filter and cutoff recovery. The new arithmetic proofs remain on paper. Ian Doxsee used Astra 6.3 extensively.

![Two shifts isolate one permitted position.](sieve/periodic-words.svg)

**Lucas sequences · Where the real and complex cases meet**

[Progress table and proof status](sieve/checkpoint-returns.md). A [returning prime](sieve/return-rank.md) of first index $H$ forces a new prime at every $Hq^e\ge13$ in the real-root family under the stated hypotheses. At $3\cdot2689^e$ the new drafts cover both $(392,391)$ and all coprime complex-root pairs with $Q\equiv2\pmod4$, for every $e\ge1$.

![Pell indices with first occurrence and returns of 5.](sieve/return-rank.svg)

The [angle test](sieve/angle-lock.md) covers arbitrary cofactors under an explicit size and sign rank condition. The same residue pattern recurs throughout the argument.

![Only the two endpoints agree in this example of a periodic residue filter.](sieve/angle-lock.svg)

A [separate argument at two levels](sieve/separated.md) gives three excluded ranges of angles in a repeated-prime case without a sign rank assumption.

![Three gaps at a proper lower level.](sieve/separated.svg)

**Lucas and Lehmer sequences · All exponents at once, for almost every prime tuple**

Fix a coprime nondegenerate sequence with complex roots, a multiplier $M\ge1$ and any number $r\ge1$ of prime bases. Our [proof draft](sieve/rotation-cube.md) gives a new prime of odd valuation outside the discriminant at **every** $M p_1^{a_1}\cdots p_r^{a_r}$ with $a_i\ge1$ for almost every tuple of distinct primes through $X$. [Lean](sieve/RotationCube.lean) checks the sign identity. The number theory and density estimate await independent review. Exceptional tuples remain possible.

![Four rotated residue pairs give a negative product.](sieve/rotation-cube.svg)

A [further draft](sieve/growing-cube.md) allows up to $\kappa\log\log X$ bases, all their nonempty subsets, and every multiplier through $(\log X)^\nu$ simultaneously, for sufficiently small positive constants. [Lean checks the rotations and exclusion](sieve/RotationTable.lean) for general sign tables. The analytic estimates are on paper.

![Counting short gaps among the reduced residues protects both signs as the multiplier grows.](sieve/growing-cube.svg)

**Lucas sequences · A returning prime forces two signs**

When the largest prime $q$ is repeated in the index and has odd valuation in its cyclotomic factor, the [returning-prime draft](sieve/return-quarters.md) predicts a quadrant at successive powers of $q$. The test applies to complex roots under the stated support and coefficient hypotheses. [Lean](sieve/HalfProjection.lean) checks the parity argument. The arithmetic comparison is a paper proof.

![A missing witness would force both signs positive, whereas both are negative.](sieve/return-quarters.svg)

**Lucas sequences · How to reuse one Jacobi test**

[Lean-checked results](sieve/mixed-tower.md) give a transfer rule for any number of repeated primes and three explicit families covering every $p^a q^b$ with $a,b\ge1$ under residue and divisibility conditions. They also cover every power of an odd inert prime for real roots.

![Four terms give a reusable negative sign in the example with P equal to 4 and Q equal to 3.](sieve/mixed-tower.svg)

**Lucas and Lehmer sequences · Fewer exceptional primes**

For complex roots, a [shared exponent period](sieve/tower-subgroup.md) gives a proposed bound of $O(X^{1-c})$ for some absolute $c>0$ on prime bases failing at any power. It also permits multiplication by any power of two from a fixed finite list. The analytic estimates await independent review.

![The test modulo seven rejects one member of each opposite pair.](sieve/tower-subgroup.svg)

**Lucas and Lehmer sequences · One set of primes for every exponent**

For any fixed coprime nondegenerate sequence with complex roots, our [proof draft](sieve/tower-signs.md) gives a new prime outside the discriminant of odd valuation at **every power** of almost every prime $p$. The same set of primes can cover every $2^b p^a$ with $a\ge1$ and $0\le b\le B$ for any fixed $B$. This still allows infinitely many exceptional primes. Both the argument and the quantitative estimate await independent review.

![Why two signs certify every power of 43 for the sequence with P equal to 1 and Q equal to 2.](sieve/tower-signs.svg)

**Real roots · What information do the Jacobi symbols retain?**

For coprime coefficients with $P>0$, $P^2>4Q$, $Q\ne0$ and either $P$ even or $4\mid Q$, a [table of symbols](sieve/jacobi-table.md) treats any odd index with at least two distinct prime factors. It reduces all the Lucas term tests away from multiples of the index to one entry per distinct prime, including subscripts with common factors. The paper argument builds on Granville’s Corollaries 6.3–6.4.

![The fifteen possible residues give a simple pattern of Jacobi symbols in the Pell example.](sieve/jacobi-table.svg)

**Lucas sequences · Every squarefree index above 30 in one complex-root family**

A [proof draft](sieve/squarefree-complete.md) gives a new prime outside the discriminant with odd exponent whenever $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$, $P^2<4Q$, and the index is squarefree and greater than 30. The example $P=1,Q=2$ fails at 30. The number of prime factors is unrestricted. Lean verifies the final counting contradictions for [one missing position](sieve/MissingBlock.lean) and [one extra position](sieve/ReturnBlocks.lean), conditional on the arithmetic inputs.

![A missing or extra position leaves the sign count even when the arithmetic requires odd parity.](sieve/squarefree-complete.svg)

**A second check using the angle between the roots**

For the same coefficients and at least three distinct odd prime factors at a squarefree index, the [angle comparison](sieve/quarter-return.md) treats a largest prime congruent to 1 modulo 4. Two tests of the same angle put it in opposite halves.

![The paired sign tests and the Jacobi test impose incompatible halves.](sieve/quarter-return.svg)

**Lucas and Lehmer sequences · Prime powers with arbitrary exponents**

For a fixed coprime nondegenerate sequence and any chosen exponent $a\ge1$, a [sieve argument](sieve/power-box.md) bounds the number of exceptional primes $p\le X$ at $p^a$ by $O(X^{7/10}\log X)$. The bound is uniform in $a$. It also treats a fixed number of varying primes. A different exponent could fail at each prime, so this still leaves a gap to Granville’s conjecture.

![Small fractional multipliers control the character sum even for large exponents.](sieve/power-box.svg)

**What if the sequence itself varies?**

Fix the allowed prime divisors of $Q$ and of the index $n$. A [height argument](sieve/uniform-gcd.md) proposes that only finitely many triples of parameters and index can have new prime exponents with gcd different from one, including the empty list. It requires $\varphi(n)\ge4$ for Lucas sequences and $\varphi(n)\ge6$ for Lehmer sequences. Both thresholds have counterexamples below them.

![The ratio of two trace factors approaches one when their common input becomes large.](sieve/uniform-gcd.svg)

**Lean · Removing the old primes**

The [formal reductions](sieve/valuations.md) apply to coprime Lucas sequences of either discriminant sign with no vanishing positive term. If $p$ avoids the discriminant, absence of an odd-exponent witness at $p^a$ is equivalent to the absolute quotient by the preceding term at $p^{a-1}$ being a square.

![At Pell index nine, dividing by the third term leaves the new prime 197.](sieve/valuations.svg)

[Research checkpoint and reproducible checks](sieve/checkpoint-blocks.md). Ian Doxsee used Astra 6.3 extensively in these drafts. The older entries below record intermediate results and their scope at the time of writing.

**Lucas and Lehmer sequences · One large prime, either sign of the discriminant**

Fix any coprime nondegenerate sequence and any positive integer $M$. Our [height argument](sieve/free-prime.md) gives a proposed effective threshold beyond which **every prime $p$ works at index $Mp$**. Here “works” means a new prime outside the discriminant appears with odd exponent. It also treats sufficiently large indices $n$ with $\operatorname{rad}(n)\le c\log n/\log\log n$ for a sequence-dependent $c>0$. The radical counts each prime factor once. [Lean](sieve/OrderDrop.lean) checks the local order calculation. The height estimates remain on paper.

![At index 15p the lower order can only be 15 after excluding the bad primes.](sieve/free-prime.svg)

[Three trace roots](sieve/trace-height.md) give an effective finiteness argument even as the coefficients vary, when the allowed prime factors of $n$ and $Q$ are fixed and $\varphi(n)\ge6$.

![A cubic equation comes from three conjugate trace roots.](sieve/trace-height.svg)

[Bounding the common exponent](sieve/gcd-height.md) strengthens the fixed-multiplier and fixed-prime-support conclusions. Eventually the new valuations have greatest common divisor one. This still leaves the general question open, including squares of arbitrarily large primes for general coefficients.

![The lists 3,9 and 3,5 illustrate the difference between odd exponents and a greatest common divisor of one.](sieve/gcd-height.svg)

**Lucas sequences · Three odd primes and their doubles**

For coprime nonzero coefficients with $Q\equiv2\pmod4$ and $P^2<4Q$, the [new Jacobi comparison](sieve/shifted-jacobi.md) gives a proposed proof for every product of three distinct odd primes and its double. The [earlier filtered proof](sieve/trifast.md) already covers the case containing 3. The new argument replaces its finite search with sign comparisons and gives further restrictions with more prime factors. [Lean](sieve/TripleSquare.lean) now derives the earlier factor-of-three restriction from the signed square and local inputs. The new comparison uses the earlier squarefree and level-3 arguments and remains on paper.

![The two remaining congruence classes lead to incompatible signs or incompatible angle bounds.](sieve/shifted-jacobi.svg)

The separate [quadratic test at 3s](sieve/decode3.md) recovers both upper rows from the lower answers and one bit for ordinary targets. It is useful for cofactors with more primes. Its unbounded consistency question remains open.

![The two rows differ only on the middle third.](sieve/decode3.svg)

**Lucas sequences · Closing the gap at 105**

For coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [paired test](sieve/bridge.md) gives a proposed proof for **every prime $q>105$** at both $105q$ and $210q$. It removes the last possible exceptions left by the smaller-field density bound below. More generally, the calculation treats every odd cofactor from 11 through 2,999 when $q$ is congruent to $1$ or $-1$ modulo that cofactor. There is no upper bound on the prime.

![Twelve tests eliminate all candidate pairs at cofactor 105](sieve/bridge.svg)

**Lucas sequences · Why 3 matters**

Our [two-quotient argument](sieve/triple.md) gives a proposed proof for every squarefree index with at least two odd prime factors and no factor of 3, for coprime coefficients with $Q\equiv2\bmod4$ and $P^2<4Q$. Without a new prime of odd valuation, two Lucas quotients would have to be ordered both ways. Lean verifies the contradiction from the character and residue inputs. The derivation of those inputs remains on paper.

![Two opposite orders for the Lucas quotients](sieve/triple.svg)

For the remaining composite cofactors, the [two-direction test](sieve/dual.md) reduces to one direction at products $3s$. [Polynomial elimination](sieve/split3.md) halves the number of unknowns at every cutoff. The [middle](sieve/center3.md), [third and quarter](sieve/quarterrank.md) cutoffs have additional restrictions. Two independent calculations exclude every eligible pair through product 2,000. The unbounded problem is open.

![Fixing the residue modulo s leaves exactly two possible targets](sieve/dual.svg)

[Which parity vectors can really occur?](sieve/realization.md) Two exact examples pass at 15 and fail at 21. A construction explains how much freedom remains when we retain only one divisor, even after [local square tests](sieve/circle.md).

![The same selected positions pass at 15 and fail at 21](sieve/realization.svg)

**Lucas sequences · What does one zero tell us?**

[Lean verifies the exact recognition test](sieve/pair_zero.md) for every pair of distinct odd primes. A single position can force two columns to agree in any one chosen row. Matching the rest of the table is essential. The initial range through 1,200 included a useful false positive at 77 for one direction.

![Two intervals leave just one gap at product 77](sieve/pair_zero.svg)

The [quarter-cutoff argument](sieve/pair_zero.md#the-quarter-cutoff) rules out both exceptional signs for every pair. When one prime is 3 it rules out the ordinary targets as well. This also removes the quarter cutoff in the system for any odd squarefree composite cofactor.

![Five identities remove the last 192 residue classes at the quarter cutoff](sieve/pair_quarter.svg)

The [short-relation theorem](sieve/pair_sparse.md) explains why a few selected equations rarely suffice as both primes grow. For any fixed row limit the fraction of cutoffs allowing even one such cancellation tends to zero.

![Fraction of cutoffs with a cancellation of at most three rows](sieve/pair_sparse.svg)

**Lucas sequences · Two columns reveal the missing residue**

Arrange the required answers in a table for two distinct odd primes. [The table has full row rank](sieve/pair_transport.md) for every pair and both exceptional signs. For ordinary targets, two columns tell us which residue to use once we know the other. At product 77 a sum of three targets passes all the linear checks, showing why selecting exactly one matters. The general exclusion remains open.

![Two columns expose three selected positions at product 77](sieve/pair_transport.svg)

**Lucas sequences · When do two lower equations agree?**

The [interval operator theorem](sieve/pair_glue.md) applies to every pair of distinct odd primes. Once each lower level can be solved separately with the prescribed upper output, at most one extra bit decides whether they can be solved together. Lean verifies the criterion even in singular cases. The unrestricted claim about the specific Lucas targets remains open.

![The mixed pair at 65 passes both parity checks but cannot occur](sieve/pair_glue.svg)

**Lucas sequences · Testing two factors at a time**

The [joint test](sieve/pair_span.md) covers an unbounded family. Take an odd squarefree index $N=hq$ with largest prime $q$. If two distinct prime factors of $h$ have product between 21 and 300, the draft gives a prime appearing for the first time with odd exponent at $N$, and another at $2N$. It assumes coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. The [Lean proof](sieve/pair-lean.md) rules out the paired floor and inverse equations through product 300. The arithmetic implication from a missing prime to these equations remains a draft.

The [unrestricted investigation](sieve/pair_fold.md) checks all 115 eligible pairs through product 600 in Python. Lean also rules out every cutoff whenever $19\mid h$ and $h/19\equiv\pm3\pmod{19}$, without a product bound. The assertion for every pair remains open.

![Two identical rows require opposite targets at level 19](sieve/pair19.svg)

![The same twelve position counts must meet three sets of equations](sieve/pair_span.svg)

## How far can the sign tests go?

These five results concern the Lucas sequence $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$ with coprime nonzero $P,Q$, $Q\equiv2\bmod4$ and $P^2<4Q$. We want a prime outside the discriminant that first appears at a given index and has odd exponent there. The [general conjecture](https://arxiv.org/abs/1212.6306) remains open. These are working drafts for review.

**How much can smaller fields decide?** For an odd squarefree composite $h$, [one equation on all units](sieve/projections.md) bounds the frequency of possible failures at $hq$ or $2hq$ as the prime $q$ varies, even allowing the coefficients to change. For $h=105$ and primes $q\equiv209\bmod420$, [exactly 27 in 32,768](sieve/projcount.md) survive this equation in the limit. Actual failures could be rarer or absent.

![The exact count of passing characters at 105](sieve/projections.svg)

**When do other primes cancel the test?** The [weighted criterion](sieve/uniformop.md) allows repeated primes previously excluded, including 257. For example, take $N=257^a M$ with $a\ge2$ and $M>1$ odd with up to 98 distinct prime factors, each of order 256 modulo 257. The argument gives the required prime at both $N$ and $2N$.

![The total cost of other prime factors when 257 repeats](sieve/uniformop.svg)

**Can more multipliers always detect a contradiction?** [One family of cutoffs](sieve/adaptive.md) passes a growing list of tests, even after shifting by powers of the cofactor in both directions. This identifies a limitation of one projection. It gives no counterexample to the conjecture.

![Two families of shifts handled by one cutoff](sieve/adaptive.svg)

**What happens at higher prime powers?** The [chain argument](sieve/towerupper.md) lowers the exponent sufficient for full rank of the new signs at many primes. It gives a separate bound at the square under extra arithmetic hypotheses.

![Sufficient exponents at 257 and 1093](sieve/towerupper.svg)

**What has Lean checked?** [One cutoff for all sine-unit tests](sieve/even-comparison.md) gives the arithmetic comparison for every odd conductor above three, including tests at its divisors. The step from a missing prime to the restricted factorization and the density count remain outside this formalization.

![Two choices of index at conductor 15](sieve/even-comparison.svg)

## One repeated prime and arbitrarily many other primes

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [new criterion](sieve/support.md) gives a prime appearing for the first time to odd order at both $N$ and $2N$ for a family of odd indices $N$ with **no bound on the number of prime factors**. For example, take any power of 7 from the second onward and multiply it by any nonempty product of odd primes congruent to 2, 3, 4 or 5 modulo 7. The general test passed for 663 choices of the repeated prime. [Lean](sieve/ShiftProducts.lean) checks the algebra that makes the number of other primes irrelevant.

![Allowed residues for other prime factors when 7 or 13 repeats](sieve/support.svg)

## A limit of fixed tests

A [new limitation argument](sieve/variable-obstruction.md) shows why one fixed finite list of rational tests at the largest prime cannot settle every squarefree index. The [shared-height formula](sieve/variable.md) lets us construct one cutoff passing the entire list, even with the old prime and angle conditions. This limits the method. Granville’s conjecture remains open here.

![One cutoff can satisfy all tests in a fixed finite list](sieve/variable-obstruction.svg)

## Eliminating the unknown cutoff at a repeated prime

For odd primes $p,r$, $7\le p\le5000$, $r\not\equiv\pm1\bmod p$, the [period test and finite checks](sieve/dualproj.md) give witnesses at $p^a r^b$ and $2p^a r^b$ for every $a\ge2,b\ge1$. The other prime $r$ has no size bound. Two equations use the same unknown counts, which cancel when we sum their translates.

![Two commuting sums of shifts cancel an unknown vector](sieve/dualproj.svg)

## Bounding the number of missing signs

A [criterion using the factors of $q-1$](sieve/upper.md) bounds the loss of rank of a binary sign matrix without building it. It gives full rank at $q=281474976715169$. Its hypotheses are restrictive, and the corresponding question at $q^2$ remains open.

![Bound on the rank loss and the largest observed loss by cofactor](sieve/upper.svg)

## Filtered sums in Lean

[Lean checks the two filtered floor sums](sieve/filtered.md) for every periodic choice of positions. At $q=29$ the kernel checks two formulations of the finite exclusion. The larger computations and the arithmetic comparison still need formal verification.

![Filter out multiples of 3 and retain the other terms](sieve/filtered.svg)

## A witness at products of two distinct odd primes

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [computer-assisted proof draft](sieve/transport.md) gives a prime appearing for the first time to odd order at each of $pq$ and $2pq$, for **all distinct odd primes** $p,q$ with $pq>15$. The primes have no upper bound. A hypothetical failure makes one prime a neighbor of a multiple of the other. This permits a finite check of 2,352 residue classes. [Lean](sieve/ThresholdBands.lean) verifies that one new endpoint preserves every eligible floor sum at once. The [second verifier](sieve/staged.md) counts from the other end and reproduces the exclusion.

![Mapping an interval to a larger list while preserving its tested parities](sieve/transport.svg)

![Classes remaining at five stages of the second verification](sieve/staged.svg)

## Three odd primes, one of them 3

For the same coefficients, the [three-prime draft](sieve/trifast.md) gives witnesses at $3pq$ and $6pq$ for **all primes $3<p<q$**. Skipping multiples of 3 leaves just two sums to compare. Two programs find the same two classes after 45 tests and eliminate both after 63 tests. This is a computer-assisted argument awaiting independent review.

![How two remaining residue classes disappear after refinement](sieve/trifast.svg)

## Two primes with arbitrary positive exponents

When at least one exponent is greater than one, the [mixed-power draft](sieve/mixed_rigidity.md) gives witnesses at $p^a q^b$ and $2p^a q^b$ for odd primes $p<q$, $q\ge7$, under a condition on how many sign patterns are missing at $q$. A separate finite check removes this condition for $7\le q\le251$. A reflection pairs a multiplier with its inverse. It removes a restriction on the residue of $q$ when $b=1$.

![Three columns remain distinct after deleting one row](sieve/mixed_rigidity.svg)

## How many sign patterns would have to be missing?

The [inverse-label argument](sieve/inverse.md) gives a necessary condition for failure in the returning-prime case. At every repeated level of the largest prime, the number of new independent constraints on possible signs would have to grow faster than linearly in that prime, by a fixed power. We still lack a matching upper bound.

![Products of prime labels isolate individual matrix entries](sieve/inverse.svg)

## Why squarefree indices are simpler

In the same family, [an elementary argument](sieve/sqfree.md) at any squarefree index with at least two odd prime factors forces the largest prime to have appeared earlier if no witness exists. Further congruences restrict that possibility. [Lean](sieve/Squarefree.lean) checks the discriminant obstruction given the residue inputs.

![At index 35 two congruences exclude both a square and a negative square](sieve/sqfree.svg)

## When every prime repeats and the largest one can return

Write $N=hq^e$ with every prime repeated, $q$ largest, $q\nmid h$ and $h$ divisible by an odd prime. In the same coefficient family the [divisor criterion](sieve/joint.md) gives a witness for every prime $q$ in an explicit progression for each such $h$, at $N$ and also at $2N$ when $N$ is odd.

![Eight classes represented by divisors of a neighbor of the largest prime](sieve/joint.svg)

[An explicit bound](sieve/rank.md) also treats sufficiently large $e$ for each $q$, without any progression requirement. It gives a threshold beyond which no additional sign dimensions can go missing.

![The bound on missing signs for six primes](sieve/rank.svg)

## A contradiction at 113 without finding the cutoff

For coprime $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, [32 paired comparisons](sieve/shifts.md) give witnesses at $N$ and $2N$ for odd squarefree $N$ divisible by 113 and at least one other prime, provided 113 is largest or the congruence in (A) excludes a returning prime. The note extends the test to 89 other primes. Taking differences also handles every product of two distinct odd primes whose larger prime is between 73 and 10,000, and some products of three.

![Two intervals leave very few positions after taking both differences](sieve/shifts.svg)

## Two restrictions on a returning prime

In the same coefficient family, suppose every prime of $N$ repeats and there are at least two odd prime factors. [Two preliminary arguments](sieve/two-routes.md) restrict a possible counterexample. Certain earlier terms can only have prime factors that are squares modulo the largest prime. At the same time the number of missing sign dimensions would have to grow faster than that prime along any sequence where it tends to infinity. Neither restriction yet excludes every case.

![A residue check at 73 and a small matrix from repeated sign patterns](sieve/two-routes.svg)

## Testing an old prime at its own powers

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, [a proof draft](sieve/windows.md) gives a primitive prime of odd multiplicity outside the discriminant at $N$ and, for odd $N$, also at $2N$. Here $N$ has at least two distinct odd prime factors, every prime repeats, and its largest prime $q$ is at most 100,000. All exponents can grow independently. For larger $q$ the draft gives two criteria and quantifies how many sign patterns would have to be missing for a counterexample.

![Two short intervals give a contradiction from the parity of row and column sums](sieve/windows.svg)

## Four slopes remove the size bound

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [four-slope proof draft](sieve/crossings.md) treats $N$ with at least two odd prime factors and every prime repeated. Remove all copies of the largest prime $q$ and call the remainder $h$. If $h$ divides neither $q-1$ nor $q+1$, the draft gives a primitive prime of odd multiplicity outside the discriminant at $N$, and also at $2N$ for odd $N$. There is no size bound. [Lean](sieve/Crossings.lean) checks the two final parity contradictions.

![Why the cutoff forces the doubled test to count both remaining units](sieve/crossings.svg)

## When every prime repeats

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, an [earlier draft](sieve/spectrum.md) handles mixed indices where every prime occurs at least twice. Write $S$ for the product of the distinct odd primes. This also allows a possible old prime. The bounds are $5\le S\le20000$ for odd indices and $5\le S\le5000$ for even ones. The exponents can grow independently without bound. The same argument handles some primes occurring once. [Lean](sieve/Spectrum.lean) verifies the final algebraic identities. The general conjecture remains open.

![Doubling the slope leaves counts over whole blocks of positions](sieve/spectrum.svg)

## A route through two sign equations

For $Q\equiv2\bmod4$ and $P^2<4Q$ under the opening assumptions, [removing one prime](sieve/descent.md) reduces the eventual witness claim to two questions about prefixes of sign vectors. Both questions remain open for unbounded moduli. A [finite check](sieve/descent.txt) through 3,000 already covers infinitely many extensions of the checked levels by a new prime. The draft gives the exact conditions and explains why a collision need not imply a Lucas exception.

![How removing a singleton and removing a repeated prime lead to different equations](sieve/descent.svg)

## How much of a large index do we need?

For $Q\equiv2\bmod4$ and $P^2<4Q$ under the opening hypotheses, the [factored-index test](sieve/compression.md) works directly on primes and binary exponents. A successful test rules out every possible cutoff for all such coefficients. An unsuccessful test leaves the index undecided.

![Why two levels can use the same parity](sieve/compression.svg)

The [product theorem under review](sieve/products.md) gives families with arbitrarily many distinct primes, squarefree products included. Choose one of nine pairs of residue classes and take any positive powers of any two or more distinct odd primes from that pair. Other examples use fixed primes and let all the exponents vary. The general conjecture remains open.

![Three possible residue sets no matter how many factors are used](sieve/products.svg)

## Two primes and unbounded exponents

For $Q\equiv2\bmod4$ and $P^2<4Q$ under the opening hypotheses, two research drafts give the following results.

* [Pairing the tests](sieve/half-step.md) gives a witness at $2^c p^a$ for **every odd prime** $p$ and $a,c\ge2$. Lean checks the [floor identities and parity obstruction](sieve/HalfStep.lean).
* [Two odd primes](sieve/odd-pairs.md) gives a witness at $p^a q^c$ and $2p^a q^c$ for odd primes $5\le p\le2000$ and $q\not\equiv0,\pm1\bmod p$, with $a\ge2,c\ge1$. There is no upper bound on $q$.

![A cutoff that fails the paired test](sieve/half-step.svg)

![A third test rules out a cutoff the first two miss](sieve/odd-pairs.svg)

Both arguments use the [same sign equation](sieve/half-step.md#1-the-common-input-for-both-two-prime-arguments). They await independent review. The arithmetic reduction and the exhaustive searches remain outside Lean.

## When the exponents grow

For $Q\equiv2\bmod4$ and $P^2<4Q$ under the opening hypotheses, two proof drafts give a witness at both $N$ and $2N$ in the following families.

* [Every prime power $N\ge25$, also $N=16$](sieve/digits.md). A complete block contributes the same parity to every test. Lean verifies [the cancellation](sieve/Block.lean) and [the finite tables](sieve/Digits.lean).
* [Two growing exponents](sieve/mixed-digits.md), with $N=3^c p^a$, $c\ge1$, $a\ge2$, $p\ge11$ prime. The proof includes an exact rational computation. The [general test](sieve/mixed-digits.md#1-a-test-for-an-arbitrary-set-of-prime-divisors) depends on the distinct primes, provided the largest occurs at least twice.

![A complete block removes the middle digit](sieve/digits.svg)

![Blocks with the same length for three different exponents](sieve/mixed-digits.svg)

Both drafts await independent review. The arithmetic reduction remains on paper. A [surviving cutoff for every odd prime from 5 onward](sieve/mixed-digits.md#4-why-the-same-test-cannot-settle-powers-of-two-times-odd-prime-powers) explains why the [paired tests](sieve/half-step.md) were needed for $2^c p^a$ with $a,c\ge2$. The all-index conjecture is open.

## Every large prime and several fixed multiples

For $Q\equiv2\bmod4$ and $P^2<4Q$ under the opening hypotheses, [seven tests](sieve/seven.md) give a proposed proof for $p,2p$ for every prime $p\ge29$. The [common arithmetic lemma](sieve/comparison.md) explains why one cutoff must pass every test. Five tests determine it modulo 24. The last two contradict each other. A [computer-assisted extension](sieve/multiples.md) covers all multipliers from 1 through 14 and also 18, 22, 26 with the same bound on $p$. Lean checks the [finite contradiction](sieve/Seven.lean) in the first argument. The general complex-root assertion at all sufficiently large indices is open.

![How seven simultaneous tests narrow the field to zero](sieve/seven.svg)

## Results from the five follow-up questions

| Question | What the new argument gives |
|---|---|
| Did the earlier proofs survive review? | [The independent audit](interval/cross.md) found no gap in composite projection or the joint comparison. [A new density calculation](interval/coverage.md) counts the primes passing the sufficient criterion. |
| Are there other periods besides the exceptional pair at 15? | [For each fixed finite set of odd primes](interval/vertical.md), only the expected periods occur at all sufficiently large levels with that support. [A separate rank bound](interval/horizontal.md) applies at individual levels. A uniform classification is open. |
| Can we descend in fields beyond degrees that are powers of two? | [Every fixed odd prime](interval/vertical.md) works at high enough powers with a residue test on the other primes. [Explicit proofs at 3](interval/odd.md) and [5](interval/five.md) start at exponent two. The [single-layer test](interval/layer.md) passed for all 131 odd prime powers with exponent at least two through 250,000. |
| How much is checked by Lean? | [General interval tests](../lean/FirstPrimes/BinaryIntervals.lean) and [cyclic polynomial tests](../lean/FirstPrimes/BinaryCyclic.lean) add 47 theorems. The new arithmetic proofs remain on paper. |
| Can complex-root failures be excluded at individual indices? | [For $Q\equiv2\bmod4$](sieve/individual.md) the calculation covers both $m$ and $2m$ for every odd $25\le m\le200001$, uniformly in the coefficients. A [sieve refinement](sieve/assessment.md) gives at most $X^{1/2+o(1)}$ prime indices up to $X$ where any allowed coefficients could fail at $p$ or $2p$. |

The real-root descent results here assume $4\mid P$, positive odd $Q$ and $P^2>4Q$. The complex-root row assumes $P^2<4Q$. Throughout, the opening coprimality and nondegeneracy conditions apply. The proof reviews are internal AI-assisted checks. No external certification or priority is claimed.

![For the sample coefficients the prime 17 is excluded by the test modulo 9 and allowed modulo 27.](interval/lifts.svg)

For $P=72,Q=1189$ the [proof at 3](interval/odd.md) predicts that every index $27\cdot5^b7^c17^e$ has a witness for arbitrary nonnegative $b,c,e$. Raising the power of three removes a specific obstruction. The smaller index need not fail when its test is inconclusive.

## How two missing primes can cancel

![At level 35 two differences by 6 give zero everywhere. One difference by 6 and one by 16 give different bits at 1 and 4.](interval/actions.svg)

For $P=72,Q=29\cdot41$, the two coefficient primes impose the same condition at level 35. Comparing twice loses the information. [Quadratic descent](descent.md) lets one unit meet both conditions at once. The two surviving bits above predict a witness at **every** $5^a7^b$ with $a,b\ge1$.

The [general interval test](interval/general.md) explains which comparisons vanish. For [prime levels](interval/binary.md) the calculation becomes a polynomial gcd. This leads to an [infinite family](interval/tower.md) and a [composite extension](interval/composite.md). Under the latter's real-root coefficient hypotheses, fix any finite set of odd primes. A positive proportion of additional primes $p$ should work simultaneously for every index built from that set and $p$, provided $p$ occurs. The [new audit](interval/cross.md) covers this draft. The additional prime is essential to the statement.

## Results and evidence

| Scope | Conclusion | Status |
|---|---|---|
| [Sampling](../lean/FirstPrimes/Stride.lean) from the odd, real-root family | Every positive stride $r$ gives a witness at $n>1$ if $rn\ge13$. For $r\ge7$ only the empty set and $\{1\}$ give square products of absolute values at distinct positive indices. | Lean |
| [Comparing signs](../lean/FirstPrimes/MovingLaw.lean) for trace norms at odd conductor $m>3$ | The Jacobi symbol has an exact correction for every real place where the linear form is negative. | Lean |
| [All coefficient types](heights.md), either sign of discriminant | Uniform finiteness for a fixed finite prime set. A separate effective result permits a growing radical. | Written proof using Faltings and a published height bound in separate arguments |
| [Odd $P$, $Q=s^2$, $s\equiv2\pmod4$](four/split.md), $\lvert P\rvert>2s$, $s>0$ | Every $n\ge5$, with sharp threshold. | Written proof using Granville’s parity witnesses |
| [Quarter-interval obstruction](../lean/FirstPrimes/QuarterObstruction.lean) | A single multiplier can distinguish two inputs of equal gcd at every odd squarefree composite level. | Lean |
| $4\mid P$, $Q=H^2$ odd, $\lvert P\rvert>2\lvert H\rvert$ | Every $n\ge4$ by the [odd](even/all-odd.md) and [even](even-indices.md) arguments. | Proof drafts |
| $4\mid P$, $Q=h^2D$ odd, $D>1$ squarefree, $D\equiv1\bmod4$, $P^2>4Q$ | Every multiple $n>5$ of $D$, [odd](quadratic.md) or [even](even-quadratic.md). | Proof drafts |
| [All positive odd $Q=h^2D$](four-d.md) with $D$ squarefree, $4\mid P$, $P^2>4Q$ | Every multiple of $8D$. The new case uses the quadratic character of conductor $4D$ for $D\equiv3\bmod4$. | Proof draft |
| [One missing odd prime](missing.md), $4\mid P$, $P^2>4Q$, $Q=h^2D$ odd, $D$ squarefree and $1\bmod4$ | For odd $n$ with $m=\operatorname{rad}(n)\ge5$, if $D/\gcd(D,m)=\ell$ is prime and powers of $\ell$ reach $\pm2$ or $\pm3$ modulo $m$. | Proof draft with composite obstructions in Lean for [2](../lean/FirstPrimes/QuarterTwoThree.lean) and [3](../lean/FirstPrimes/QuarterTransport.lean) |
| [One missing prime through ten million](interval/README.md) | In the preceding row with $m\le10^7$, replace the power condition by $\ell\not\equiv\pm1$ modulo $m$, excluding $\pm4$ at 15. | Written reduction and exhaustive calculation |
| [Several missing primes](interval/joint.md) | The same real-root hypotheses with $D\equiv1\bmod4$ and a surviving product of differences. | Proof draft |
| [Quadratic descent](descent.md) | Ten radicals including 35, both odd classes of $D$, unbounded numbers of prime factors of $D$ subject to the stated residue test. | Written proof and [independent checks](review/descent.md) |
| [Missing factor of four](missing-two.md), same coefficient assumptions except $D\equiv3\bmod4$ | Every odd multiple of $D$. | Proof draft |
| [Complex roots, fixed multiplier](sieve/pairs.md) | At most $O_{P,Q,M}(\sqrt X(\log X)^2)$ exceptions among indices $Mp$ with $p\le X$ prime. For powers of two including 1, [one log suffices](sieve/prime-sieve.md). | Proof draft |
| [Complex roots, growing multipliers](sieve/uniform.md) | For each fixed sequence and sufficiently small $\varepsilon>0$, almost every index with a prime factor greater than $n^{1-\varepsilon}$ has a witness. This gives a positive lower density of successful indices. | Proof draft |
| [Complex roots, all indices](sieve/density-one.md) | For each fixed sequence, $o(X)$ exceptions up to $X$. The same method covers irrational endpoints of finite type with rational cuts. | Proof draft with [internal review](review/density-one.md) |
| [Threshold search](threshold/README.md) | 18 failures in 140,068,747,776 tests. None above 30. | Finite calculation |

These are research drafts. No claim of priority or of a solution in general. Ian Doxsee used **Astra 6.3 extensively**, including for mathematical discovery, proof attempts, code and exposition. ChatGPT and Codex assisted with further mathematical exploration, formal proofs, testing and writing.

## What the new arguments cover

![For P=16 and Q=21, every odd multiple of 7 in the range is covered. Only those divisible by 21 were in the earlier progression.](missing.svg)

For real roots, the [new argument](missing.md) enlarges the number field while keeping the original index. The extra embeddings compare two quarter intervals. A failure would force the sign changes to repeat after multiplying the input by the missing prime. [Lean rules out this repetition](../lean/FirstPrimes/QuarterTransport.lean) when the squarefree level has at least two primes, is coprime to 6 and a power of the multiplier reaches 3 or its negative. [Doubling in Lean](../lean/FirstPrimes/QuarterTwoThree.lean) handles powers reaching 2 or its negative at every odd squarefree composite level, including multiples of 3. The arithmetic application remains on paper.

For complex roots, [two test primes](sieve/pairs.md) can be chosen to disagree on a residue. Counting these disagreements gives a stronger sieve. The [uniform argument](sieve/uniform.md) lets the multiplier grow. A [further draft](sieve/density-one.md) averages over the multiplier and gives density one by this route. The [earlier Lucas and Lehmer draft](../../dominoes/lucas-density.md) already proposes a stronger density estimate by a different method. The interval proof also applies to a moving irrational endpoint without any sequence. Neither density argument rules out infinitely many exceptional indices.

## Why the quarter matters

A real conjugate of a cyclotomic trace $2\cos(2\pi j/k)$ is negative precisely on the upper quarter of our representatives, $k/4<j<k/2$. Sum $\lfloor jx/k\rfloor$ there over $j$ coprime to $k$. At level 15 we add just two floors. Multiplying by 7 changes the parity for one input but leaves it alone for another, even though both are coprime to 15.

![At level 15 multiplication by seven changes the sum from zero to four at one and from four to thirty-five at seven.](quarter.svg)

The [Lean theorem](../lean/FirstPrimes/QuarterObstruction.lean) proves such a disagreement exists at **every odd squarefree level with at least two prime factors**. The two inputs must have the same gcd with the level, which need not be one. This gives us a target for the arithmetic. If a missing witness would make every change depend only on the multiplier and the gcd, we have a contradiction. With nonsquare $Q$ there is an extra sign. Comparing two inputs cancels it in the conductor range of the drafts.

| Example | Indices illustrating the scope |
|---|---|
| $P=4,Q=1$ | $4,5,6,7,8,\ldots$ including powers of two |
| $P=8,Q=5$ | $10,15,20,25,30,\ldots$ from the conductor-divisibility argument |
| $P=4,Q=3$ | $3,9,15,21,\ldots$ and $24,48,72,96,\ldots$ from two different proofs |
| $P=1,Q=2$ | At $M=1$ count failures along $2,3,5,7,11,\ldots$. At $M=6$ count them along $12,18,30,42,66,\ldots$. The bounds allow individual exceptions, including 30. |

The [review notes](review/README.md) record attempts to break the proofs, including a false dyadic substitution and a false norm assertion at a reduced conductor. The current drafts incorporate repairs. The main open issue is a uniform argument for arbitrary coefficients and indices. In particular the prime-index estimates allow infinitely many exceptions and their constants can depend on the multiplier.

## Four examples to keep in mind

| Starting point | Calculation | What it illustrates |
|---|---|---|
| Fibonacci, every ninth term | $F_9/34=1$, $F_{18}/34=76$, $F_{27}/34=5777$ | The new coefficients are $76,-1$. An even coefficient can be reached by sampling. |
| $P=1, Q=2$ | $U_{16}=3\cdot31$, $U_4=-3$ | The discriminant is $-7$. The prime 31 is new, while 3 is old. |
| $P=7, Q=4$ | $U_5=31\cdot59$ | Both primes are new. The doubled conductor proof applies even though neither $7+4$ nor $7-4$ is a square. |
| $P=4, Q=1$ | $U_7=41\cdot71$ | The positive-sign norm is 41. At $m=7$ the indices $j=2,3$ lie in the upper quarter. Their floors at multiplier 3 are 0 and 1, detecting a nonsquare. |

## How sampling and sign changes work

Write $V_r=\alpha^r+\beta^r$ for the companion sequence, starting at $2,P$. The sampled sequence has coefficients $V_r,Q^r$ and term $U_{rn}/U_r$. A prime first appearing at $rn$ does not divide $U_r$ when $n>1$, so its exact exponent survives. The converse also holds if all primes dividing $r$ divide $n$. The Lean file uses $C=-Q$ and takes the starting $P$ positive in the existence results. Replacing $P$ by $-P$ changes only alternating signs. In particular stride three gives $(P(P^2-3Q),Q^3)$ for every $n\ge5$. The same transfer applied to Granville's Theorem 3 gives $rn\ge7$, $n>1$ for samples of his real-root family $Q\equiv2\pmod4$ on paper.

Put $\xi_j=2\cos(2\pi j/m)$ for $0<j<m/2$ coprime to $m$. The old comparison used positivity of $b+v\xi_j$ at every $j$. [MixedSigns](../lean/FirstPrimes/MixedSigns.lean) keeps the negative signs in the matrix calculation. [TraceParity](../lean/FirstPrimes/TraceParity.lean) and [MovingCut](../lean/FirstPrimes/MovingCut.lean) give the odd absolute norm and comparison for arbitrary coprime coefficients. [MovingLaw.lucas](../lean/FirstPrimes/MovingLaw.lean) specializes this calculation to odd Lucas coefficients without assuming positive discriminant. A correction bit is added for each negative place at which the test unit is also negative. Proving that the resulting signs force a new prime at every large index remains open.

## What happens at small indices?

The [larger search and sieve proof](threshold/README.md) cover $1\le P,\lvert Q\rvert\le 30000$ through index 140 starting at 13. An earlier [search](scan.py) across **48,924** sequences with $1\le P\le200$ and $1\le |Q|\le200$ found **13 exceptions** at indices 13 through 150, all at 13, 14, 16, 18 or 30. There were no exceptions between 31 and 150 in this box. See the [full counts](scan.txt). This does not establish a universal threshold.

For instance $P=1,Q=8$ gives
$$
U_{30}=-7\cdot23\cdot29^2\cdot41\cdot281\cdot6599.
$$
Only 29 is new and it occurs twice. With $P=2,Q=-1$ the new part at the same index is $31^2$. Any threshold valid for all pairs would have to be at least 31.

The search removes all prime factors shared with the discriminant or a term $U_{n/p}$ for a prime $p\mid n$, by taking gcds until coprime. To see why this suffices, a prime dividing $U_n$ is coprime to $Q$. Outside the discriminant its first index is the multiplicative order of the reduced root ratio, hence divides $n$. Any proper divisor of $n$ divides at least one $n/p$. The remaining part is a square exactly when there is no witness.

## What to check first

1. In [the height proof](heights.md), check the square class when the trace polynomial has odd degree, then the dependence on the degree in the effective estimate. The [alternate Fourier argument](fourier/smooth.md) is narrower, but its nonvanishing lemma may have uses beyond the height proof.
2. In [the doubled conductor proof](four/split.md), check the reference sign and the lifts of the parity witnesses in the extra-prime case.
3. In [the all-odd proof](even/all-odd.md), check the signed four-term relation before reducing modulo two, then the divisibility required at a single prime level. The [independent quarter-interval argument](even/split.md) covers many subfamilies without the weighted paths.

## Reproduce the checks

Run from this directory with Python 3.10+, SymPy and a C++17 compiler. The tests below use exact arithmetic. The [Lean instructions](../lean/README.md#reproduce) cover the machine proofs.

~~~sh
python3 scan.py
python3 check_heights.py
python3 four/check.py
python3 even/check.py
python3 even/pairs.py
g++ -std=c++17 -Wall -Wextra -O3 even/verify.cpp -o /tmp/quarter-check
/tmp/quarter-check
python3 fourier/verify.py
~~~

Compare with the [height checks](heights.txt), [doubled conductor checks](four/check.txt), [quarter symbols](even/check.txt), [pair identities](even/pairs.txt), [integer certificate](even/verify.txt) and [Fourier diagnostics](fourier/checks.txt). The finite computations test identities and examples. They cannot establish the infinite conclusions by themselves.
