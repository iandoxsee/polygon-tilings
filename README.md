# Polygon tilings

Can two tilings of the same board be trapped forever, with no way to move from one to the other? Can you cut a regular hexagon into six pieces with the same area and six different shapes? Explore these questions in twelve research notes and [six follow-up investigations](explorations/README.md).

**[Start here · A beginner’s walkthrough of all 18 notes](WALKTHROUGH.md)**

**Missing pictures or slow connection?** [Download the original 46 tiling illustrations in one offline gallery](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/guide/polygon-tilings-gallery.zip) (135 KB ZIP). Unzip it and open the HTML file in your browser. You can also [save the HTML file directly](guide/polygon-tilings-gallery.html) using GitHub’s **Download raw file** button.

> **Heavy use of Astra.** Ian Doxsee used Astra extensively to explore conjectures, develop proposed proofs, write and run search and verification code, and draft these notes. This includes the mathematics as well as the exposition. [How to evaluate the evidence](WALKTHROUGH.md#reading-the-evidence)

[**Why these five problems?**](DIRECTIONS.md) · [**Literature review and priorities**](LITERATURE.md) · [Search log](searches.tsv) · [Verification commands](README.md#reproduce-the-checks)

**Drafts for independent review.** We make no claim of priority. Each note identifies the source problem and what the computation checks. The drafts await peer review. The [Lean package](working-notes/lean/README.md) identifies the specific statements checked by a proof assistant.

**Robinson’s primitive Pell squares** · [Dedicated repository](https://github.com/iandoxsee/primitive-pell-squares) · [Current paper (PDF)](https://github.com/iandoxsee/primitive-pell-squares/blob/main/primitive-pell-squares.pdf) · [Verification programs](https://github.com/iandoxsee/primitive-pell-squares/tree/main/paper/anc) · [Earlier working draft](dominoes/pell-manuscript.md)

**[Lucas and Fibonacci theorem in Lean](working-notes/lean/proof.md)** · [Formal proof](working-notes/lean/FirstPrimes/Unrestricted.lean) · [Research draft](working-notes/fibonacci/unrestricted.pdf) · [Read the argument and reproduce the checks](working-notes/fibonacci/README.md) · [What Lean verifies](working-notes/lean/README.md)

[**Standalone proof package**](working-notes/fibonacci/release/README.md) · [Reader's version of the theorem](working-notes/fibonacci/release/Check.lean) · [Literature and review questions](working-notes/fibonacci/release/REVIEW.md)

[**Lucas extensions**](working-notes/lucas-frontier/README.md) · [Quarter intervals in Lean](working-notes/lean/FirstPrimes/QuarterObstruction.lean) · [Missing primes](working-notes/lucas-frontier/missing.md) · [Prime powers and periods](working-notes/lucas-frontier/interval/README.md) · [Individual indices](working-notes/lucas-frontier/sieve/individual.md) · [Complex-root density](working-notes/lucas-frontier/sieve/density-one.md) · [Search above 30](working-notes/lucas-frontier/threshold/README.md)

At every Fibonacci index from 13 onward, some prime appears for the first time with odd exponent. The Lean proof covers every index in a family of Lucas sequences with coprime odd coefficients and positive discriminant. The [kernel replay](working-notes/lean/replay.txt) includes the final theorem. Independent review is pending.

![Two example indices lead to one parity contradiction](working-notes/fibonacci/unrestricted.svg)

**Lucas sequences · Both signs of Q and a second splitting** · [Theorems and proof](working-notes/lucas-frontier/sieve/signed-cutoffs.md) · [Lean statements](working-notes/lucas-frontier/sieve/CheckSigned.lean) · [Sampling and limitations](working-notes/lucas-frontier/sieve/high-digit.md) · [Rebuild](working-notes/lucas-frontier/sieve/verify_signed.sh) · [Transcript](working-notes/lucas-frontier/sieve/signed-lean.txt)

For coprime integers $P,Q$ with $P^2>4Q$ and $v_2(Q)=2$ or $3$, **either sign of $Q$ now works**. From a calculable cutoff onward, every term has a prime outside the discriminant that appears for the first time to odd order. Lean also proves this for **all positive squares** with $v_2(Q)=4$ or $6$. The smaller cutoffs depend on the odd squarefree part of the quantity in the diagram. [See how to compute it](working-notes/lucas-frontier/sieve/signed-cutoffs.md).

![For the same Q, different P can change the small cutoff. The green rays start at 13 and 7.](working-notes/lucas-frontier/sieve/signed-cutoffs.svg)

Taking every $d$th term and dividing by $U_d$ transfers the theorem to matching coefficient pairs with arbitrarily high powers of two in $Q$. For every fixed base in the two signed valuation classes, all sufficiently large strides give a witness at **every index from 2**. The [limits on recovering the original binary test](working-notes/lucas-frontier/sieve/high-digit.md) explain why this still leaves general multiples of 16 open. Ian Doxsee used Astra 6.3 extensively. Independent review is pending.

![At stride seven, indices 14 and 21 give witnesses at sample indices 2 and 3.](working-notes/lucas-frontier/sieve/high-digit.svg)

**Lucas sequences · Recovering information modulo eight** · [Proof and index rule](working-notes/lucas-frontier/sieve/norm-sixteen.md) · [Lean statement](working-notes/lucas-frontier/sieve/CheckNorm.lean) · [Rebuild](working-notes/lucas-frontier/sieve/verify_norm.sh)

At exactly four factors of two in $Q$, a norm calculation covers infinitely many indices for **every** coprime real-root pair, including nonsquare $Q$ of either sign. For example, take any odd squarefree multiple $m>3$ of three. At $P=47$, the theorem gives a witness at $2m$ when $Q=48$ and at $m$ when $Q=-48$. This result does not guarantee a consecutive tail for general nonsquares.

![The norm is 3 or 5 modulo eight, which rules out a square of either sign.](working-notes/lucas-frontier/sieve/norm-sixteen.svg)

**Lucas sequences · Exact square criterion** · [Proof and example](working-notes/lucas-frontier/sieve/square-criterion.md) · [Lean equivalence](working-notes/lucas-frontier/sieve/SquareRelations.lean) · [Lattice argument](working-notes/lucas-frontier/sieve/lattice-digit.md) · [Rebuild 38 modules](working-notes/lucas-frontier/sieve/verify_lattice.sh)

For coprime coefficients with $P^2>4Q$ and $4\mid Q$, Lean proves that a witness is missing at any given $n>3$ exactly when $|U_n|$ can be multiplied by a set of distinct earlier absolute terms at proper divisors of $n$ to make a square. This test covers every index factorization. The new lattice construction below turns this criterion into a proof of consecutive cutoffs for positive $Q$ with $v_2(Q)=2$ or $3$.

![A missing witness produces a square product at index four.](working-notes/lucas-frontier/sieve/square-criterion.svg)

**Lucas sequences · Consecutive cutoffs proved in Lean** · [Proof and bounds](working-notes/lucas-frontier/sieve/four-families.md) · [Four families](working-notes/lucas-frontier/sieve/CheckFamilies.lean) · [General statement](working-notes/lucas-frontier/sieve/GeneralFamilies.lean) · [Rebuild](working-notes/lucas-frontier/sieve/verify_families.sh) · [Transcript](working-notes/lucas-frontier/sieve/families-lean.txt)

Take coprime integers $P,Q$ with $P^2>4Q$. For **every positive $Q$ divisible by 4 but not by 16**, Lean proves that every sufficiently late term has a prime outside the discriminant appearing for the first time to odd order. The cutoff works for both signs of $P$ and depends only on the odd squarefree part of $Q$. For odd $u$ the proof gives **every index from 13** for $Q=4u^2,12u^2$ and **from 25** for $Q=8u^2,24u^2$.

![Four families with every position covered starting at 13 or 25.](working-notes/lucas-frontier/sieve/four-families.svg)

The [arithmetic construction](working-notes/lucas-frontier/sieve/four-families.md) uses an explicit ideal to compare two integral pairings. [Adjustable bounds](working-notes/lucas-frontier/sieve/GeneralPowers.lean) reduce the exponent of the divisor sum from 4 to $2+2/r$ for any positive integer $r$, with a constant depending on $r$. Ian Doxsee used Astra 6.3 extensively. Independent review is welcome.

![The ideal generated by A and y squares to the principal ideal generated by A.](working-notes/lucas-frontier/sieve/ideal-step.svg)

[Earlier proof draft](working-notes/lucas-frontier/sieve/split-four.md) · [Additional families and finite calculations](working-notes/lucas-frontier/sieve/cutoff-lean.md) · [Separate argument for 5 when $Q=4u^2$](working-notes/lucas-frontier/sieve/lehmer-even.md) · [Nonreal roots](working-notes/lucas-frontier/sieve/full-columns.md)

![At index 35 the parity test takes two different values.](working-notes/lucas-frontier/sieve/split-four.svg)

**Lucas sequences · Can smaller fields explain a late failure?** · [Removing many lower levels at once](working-notes/lucas-frontier/sieve/deep-lucas.md) · [Stronger test for nonreal roots](working-notes/lucas-frontier/sieve/short-signatures.md) · [Lean counting proof](working-notes/lucas-frontier/sieve/ShortRank.lean) · [Rebuild](working-notes/lucas-frontier/sieve/verify_cutoffs.sh)

**Lucas sequences · What survives when we remove inherited square classes?** · [New rank bound and its limits](working-notes/lucas-frontier/sieve/sparse-frobenius.md) · [Lean integer test](working-notes/lucas-frontier/sieve/ExactWitness.lean) · [Lean multiplicity bound](working-notes/lucas-frontier/sieve/SparseMultiplicity.lean) · [Rebuild](working-notes/lucas-frontier/sieve/verify_sparse.sh)

**Lucas sequences · Can earlier terms hide every new prime?** · [Integer test](working-notes/lucas-frontier/sieve/escape-filter.md) · [Lean proof of the square-class restriction](working-notes/lucas-frontier/sieve/FilteredMass.lean) · [Rebuild](working-notes/lucas-frontier/sieve/verify_filtered_mass.sh)

If a term lacks a new prime of odd exponent outside the discriminant, remove the contributions from earlier terms by filtering on the small primes of the index. Our draft shows that the remaining integer must be a square times a factor of comparatively small logarithm. The missing step is to rule this out for all sufficiently large indices of one fixed sequence.

![Degree of the target factor before and after filtering](working-notes/lucas-frontier/sieve/escape-filter.svg)

[Earlier witnesses at divisors](working-notes/lucas-frontier/sieve/escape-forest.md) · [A conditional all-index argument](working-notes/lucas-frontier/sieve/escape-global.md) · [Independent sign constraints](working-notes/lucas-frontier/sieve/escape-complex.md) · [Exact tests](working-notes/lucas-frontier/sieve/audit_escape_filter.py)

**Lucas sequences · One prime tests infinitely many indices** · [Proof draft](working-notes/lucas-frontier/sieve/rank-independence.md) · [Residue calculation](working-notes/lucas-frontier/sieve/audit_rank_independence.py) · [Lean descent](working-notes/lucas-frontier/sieve/KummerDescent.lean)

Let $H$ be the first index where $q$ divides a term. Among primes with $2107\mid H$, our proposed test certifies a new prime of odd exponent outside the discriminant at **every** $Hq^a$, $a\ge1$, for about 99.979% of those primes. This conditional percentage also works across any fixed finite list with $2107$ dividing each first rank. Real and complex roots are both allowed. The general conjecture remains open.

![A single residue calculation testing every return in the example](working-notes/lucas-frontier/sieve/rank-independence.svg)

[How the four readings work](working-notes/lucas-frontier/sieve/one-sided-dyadic.md) · [The correction for opposite signs](working-notes/lucas-frontier/sieve/oriented-trace.md) · [How far a sign cutoff must be from either end](working-notes/lucas-frontier/sieve/end-budget.md) · [Lean grid lemma](working-notes/lucas-frontier/sieve/GridEvaluation.lean)

**Lucas sequences · How one failure constrains every other sequence** · [Comparison proof](working-notes/lucas-frontier/sieve/common-failure.md) · [Lean algebra](working-notes/lucas-frontier/sieve/DyadicComparison.lean)

Take any fixed finite list of distinct normalized nonreal Lucas sequences with $Q\equiv2\pmod4$. Look at every sequence at both $N$ and $2N$. Our draft says that for every sufficiently large odd $N$, **at most one** of all those terms can lack a new prime outside the discriminant to odd order. Even a growing list is possible. A single isolated failure remains possible.

![Four changes in the signs around a circle](working-notes/lucas-frontier/sieve/common-failure.svg)

**Testing all repeated primes together** · [Proof](working-notes/lucas-frontier/sieve/every-repeat.md) · [Arbitrary moving angles](working-notes/lucas-frontier/sieve/all-strides.md)

At a nonconstant sign pattern forced by a failure, a large space of missing unit signs must remain even after supplying all patterns from dropping a repeated odd prime. This estimate allows arbitrarily many primes and arbitrary exponents at odd conductors. The more general choice of local tests has a size restriction.

![Two differences remove both lower levels](working-notes/lucas-frontier/sieve/every-repeat.svg)

![Reflected boundary changes factor into two pairs](working-notes/lucas-frontier/sieve/all-strides.svg)

**What remains for the eventual question** · [Sampling and common multiples](working-notes/lucas-frontier/sieve/stride-window.md) · [Lean checks](working-notes/lucas-frontier/sieve/polynomial-window-lean.txt)

A paper height estimate reduces the problem for fixed coefficients to a finite range of samples for each large squarefree index. Lean checks the conditional reduction. The uniform witness theorem in that range is open.

![Two matched levels give one common multiple](working-notes/lucas-frontier/sieve/stride-window.svg)

**Where divisor tests lose information** · [Simultaneous Jacobi tests](working-notes/lucas-frontier/sieve/tower-barrier.md)

Even with fixed coefficients, all the indicated tests can pass at once when the term has a new prime to odd order. The argument includes both real and nonreal roots. These drafts used Astra 6.3 extensively and await independent review.

![What the three groups of tests can see](working-notes/lucas-frontier/sieve/tower-barrier.svg)

**Lucas sequences · All large squares for a coefficient family** · [Proof draft](working-notes/lucas-frontier/sieve/three-weight.md)

If $Q$ is a power of three from 9 onward, our draft gives a first prime divisor outside the discriminant with odd exponent at **every sufficiently large squareful index**. This includes all large perfect squares. The result assumes fixed coprime nonzero integer coefficients and a nontorsion root ratio. It also covers some mixed values of $Q$. The proof still needs independent review.

![Which primes first appear at index 100?](working-notes/lucas-frontier/sieve/three-weight.svg)

**Lucas sequences · Which missing signs could explain a failure?** · [Projected rank](working-notes/lucas-frontier/sieve/projected-rank.md) · [Removing shorter periods](working-notes/lucas-frontier/sieve/primitive-gap.md)

For fixed nonreal roots with $Q\not\equiv2\bmod4$, consider an index $n$ where no new prime outside the discriminant occurs to odd order. Even after discarding the characters that cannot explain such a failure, the draft still requires at least a constant times $\sqrt n$ missing independent sign patterns when the number of distinct index primes is bounded. The primes and exponents may vary. A slower growth condition gives $n^{1/2-o(1)}$.

![Four samples preserve one change in a sign pattern](working-notes/lucas-frontier/sieve/projected-rank.svg)

For two odd index primes, a separate draft tests whether shorter periods can account for the entire pattern. Under the stated sampling and group hypotheses they cannot, even when their least common multiple is the full period. Both bounds are necessary conditions for failure. We lack general upper bounds to contradict them.

![Two shorter periods combine into a pattern of full period](working-notes/lucas-frontier/sieve/primitive-gap.svg)

Lean checks [composite-modulus counting steps](working-notes/lucas-frontier/sieve/CompositeLine.lean), [cyclic inversion](working-notes/lucas-frontier/sieve/CyclicInversion.lean) and [Mersenne orders](working-notes/lucas-frontier/sieve/MersenneOrders.lean). The overall proofs await independent review.

**Lucas sequences · Every sufficiently large cube** · [Main proof draft](working-notes/lucas-frontier/sieve/third-power.md) · [Two signs](working-notes/lucas-frontier/sieve/odd-phase.md) · [Higher powers of two](working-notes/lucas-frontier/sieve/four-q.md)

For each fixed nondegenerate Lucas sequence with coprime nonzero integer coefficients, our draft gives a new prime outside the discriminant occurring to odd order at every sufficiently large index where **each prime occurs at least twice and the largest at least three times**. The earlier three-copy argument required a common prime with $Q$. The starting point depends on the sequence.

![Three copies of the largest prime](working-notes/lucas-frontier/sieve/third-power.svg)

For [squarefree indices with nonreal roots](working-notes/lucas-frontier/sieve/moving-gap.md), the new tests permit missing signatures and remove the generator requirement. They still leave cases open, including products of two primes. The [Lean sign contradiction](working-notes/lucas-frontier/sieve/OddPhase.lean) and [Lean Frobenius calculation](working-notes/lucas-frontier/sieve/InertSign.lean) check intermediate steps. The number-field and height arguments await independent review.

![How a short period constrains the possible divisors](working-notes/lucas-frontier/sieve/moving-gap.svg)

**Lucas sequences · Can one more sign rule out a square?** · [Inverse character](working-notes/lucas-frontier/sieve/inverse-orbit.md) · [Second conductor](working-notes/lucas-frontier/sieve/second-conductor.md) · [Squarefree tests](working-notes/lucas-frontier/sieve/opposite-sign.md) · [Inert primes](working-notes/lucas-frontier/sieve/inert-sign.md)

For a fixed sequence, our proof draft lowers the largest prime’s required multiplicity from four to **three** when the index shares a prime with $Q$ and every other prime occurs at least twice. The newer proof above removes the shared-prime restriction. A second space of square roots supplies the extra information.

![How a second space increases the number of comparisons](working-notes/lucas-frontier/sieve/inverse-orbit.svg)

For nonreal roots with odd coefficients, a different argument tests indices $pq$ and $2pq$ with $3<p<q$ prime. Both primes can grow together. The draft requires a [binary rank test at the larger prime](working-notes/lucas-frontier/sieve/opposite-sign.md) and sufficiently large $q$. For real roots, [two primes dividing the index](working-notes/lucas-frontier/sieve/inert-sign.md) can sometimes force incompatible signs even at squarefree indices.

![Tripling the folded residues modulo 17](working-notes/lucas-frontier/sieve/opposite-sign.svg)

![Two conflicting signs at index 1105](working-notes/lucas-frontier/sieve/inert-sign.svg)

[Lean sign averages](working-notes/lucas-frontier/sieve/MersenneBias.lean) and [Lean difference equation](working-notes/lucas-frontier/sieve/ShiftEquation.lean) verify intermediate steps. The full arguments await independent review.

**Lucas sequences · How much repetition is enough?** · [Largest-prime bound](working-notes/lucas-frontier/sieve/fourth-full.md) · [Complex roots](working-notes/lucas-frontier/sieve/one-character.md) · [Quadratic descent](working-notes/lucas-frontier/sieve/quadratic-orbits.md) · [Composite moduli](working-notes/lucas-frontier/sieve/composite-negative.md)

For each fixed nondegenerate Lucas sequence with nonzero coprime integer coefficients, our new proof draft gives a first prime outside the discriminant with odd valuation at **every sufficiently large index where each prime occurs at least twice and the largest occurs at least four times**. This includes all sufficiently large fourth powers. It allows both real and nonreal roots. The starting index may depend on the sequence.

![Repetition at the largest prime and what remains open](working-notes/lucas-frontier/sieve/fourth-full.svg)

For real roots, a quadratic field also lets us test a growing index prime without increasing the field degree. The [precise hypotheses](working-notes/lucas-frontier/sieve/quadratic-orbits.md) include a lower bound on repetition. The [Lean descent](working-notes/lucas-frontier/sieve/QuadraticLift.lean) and [sign average](working-notes/lucas-frontier/sieve/OrbitBias.lean) check parts of the arguments. The arithmetic and height estimates still need independent review.

![The two cosets of squares for the prime 43](working-notes/lucas-frontier/sieve/quadratic-orbits.svg)

**Lucas sequences · Which indices could still fail?** · [A factor of three](working-notes/lucas-frontier/sieve/three-sign.md) · [Sparse products](working-notes/lucas-frontier/sieve/sparse-products.md) · [Missing signatures](working-notes/lucas-frontier/sieve/sparse-rank.md) · [Nonreal roots](working-notes/lucas-frontier/sieve/original-angle.md) · [Audit](working-notes/lucas-frontier/sieve/squareful-audit.md) · [Lean checks](working-notes/lucas-frontier/sieve/sparse-lean.txt)

Fix a nondegenerate Lucas sequence with coprime nonzero integer coefficients. We seek a prime outside the discriminant that appears for the first time at the given index with odd exponent. For real roots, our proof drafts now imply that **every sufficiently late failure needs a prime at least five appearing exactly once in the index**. This covers all sufficiently large $3p^2$ and $6p^2$ for prime $p$, and allows any number of repeated primes.

![Illustration of the proof when three is the only prime occurring once](working-notes/lucas-frontier/sieve/three-sign.svg)

The threshold may depend on the coefficients. The [earlier estimates](working-notes/lucas-frontier/sieve/escape.md) cover sufficiently large squareful indices for real roots, and for nonreal roots when the coefficient product is even or nine divides the index. The unrestricted nonreal squareful case remains open. General squarefree indices remain open. The Lean checks verify parts of the new arguments. Independent review is pending.

![Using the same sign row twice](working-notes/lucas-frontier/sieve/frobenius-signs.svg)

A separate argument constrains the unit signs that a squarefree failure would require. Small examples show why its size hypothesis matters.

![Small failure of the rank test after projection](working-notes/lucas-frontier/sieve/folded-21.svg)

These are working papers awaiting independent review. Lean checks selected implications with explicit hypotheses. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, verification and writing.

**Lucas sequences · Four equal square classes are enough** · [Orbit proof and scope](working-notes/lucas-frontier/sieve/square-orbits.md) · [Reflection](working-notes/lucas-frontier/sieve/reflection-grid.md) · [Sign separation](working-notes/lucas-frontier/sieve/isolated-jump.md) · [Depth three](working-notes/lucas-frontier/sieve/edge-support.md)

The latest combined tests cover all **170 composite squarefree supports from 35 through 1200 coprime to six** for two coefficient families. For odd P and Q with Q congruent to 5 or 7 modulo eight, both index parities work and each odd prime can occur to any positive exponent. For Q divisible by four but not eight, the result here is at N and 2N. Both root types are allowed. The unrestricted theorem remains open.

![Four of six labels at 221 suffice without doubling](working-notes/lucas-frontier/sieve/square-orbits.svg)

The reflection argument gives an explicit way to append a prime to any nonempty squarefree support coprime to six and force a nonsquare ratio. With no added prime the ratio test passed all 4,808,665 eligible composite supports through 20 million. A separate arithmetic step connects that test to a first prime of odd valuation.

![Four ways to extend a prescribed support](working-notes/lucas-frontier/sieve/reflection-grid.svg)

One short relation between signs can distinguish all the cutoffs. At depth three, keeping track of collisions also allows larger steps between conjugates.

![Isolating a boundary at 1537](working-notes/lucas-frontier/sieve/isolated-jump.svg)

![The overlap equations at 655](working-notes/lucas-frontier/sieve/edge-support.svg)

These are computer-assisted proof drafts. The scripts check finite certificates. Lean verifies selected algebraic steps. The arithmetic needs independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, tests and writing.

**Lucas sequences · Where the comparison still loses information** · [Sign recovery](working-notes/lucas-frontier/sieve/sign-recovery.md)

On the same 170 supports as the comparison below, unit signs distinguish every cutoff up to the two equivalent ends. Separating signs from the class group calculation raises the combined count from 100 to **121 of 170** for the specified odd coefficients and index parity. The cutoff check is finite. The arithmetic remains a proof draft. Lean checks a common-kernel argument. Ian Doxsee used Astra 6.3 extensively.

![The first 100 supports, then 13 and 8 more by two further comparisons](working-notes/lucas-frontier/sieve/sign-recovery.svg)

**Lucas sequences · What can one test see when another fails?** · [A trace across the whole index](working-notes/lucas-frontier/sieve/paired-support.md) · [Fourth powers](working-notes/lucas-frontier/sieve/fourth-powers.md) · [Halving at composite indices](working-notes/lucas-frontier/sieve/composite-half.md) · [What a missing pair means](working-notes/lucas-frontier/sieve/paired-signs.md)

A new prime must appear to an odd power and stay outside the discriminant. For 655 the earlier character comparison has no usable character. Halving on an elliptic curve now gives a draft proof there for all admissible coefficients, including complex roots, and at every index made from positive powers of 5 and 131 and any power of 2.

![The least root at different real embeddings at 655](working-notes/lucas-frontier/sieve/composite-half.svg)

The full trace rules out a square ratio for families with unboundedly many prime factors. Recovering that ratio from failure is a separate step. In a fixed comparison for odd coefficients, the three witness tests together cover 100 of 170 composite squarefree supports prime to six from 35 through 1200, with the index parity specified in the trace note. The union includes earlier results.

![A trace first separates at the eighth step at 329](working-notes/lucas-frontier/sieve/paired-support.svg)

Even when every odd-order comparison loses a signal, a shift by four can retain it. Paired zeros in the ordinary character comparison also have a class number interpretation.

![A four-step shift detects a difference at 2321](working-notes/lucas-frontier/sieve/fourth-powers.svg)

![One zero and a missing inverse pair give different information](working-notes/lucas-frontier/sieve/paired-signs.svg)

These are proof drafts. Two Lean files check selected algebraic arguments. The arithmetic needs independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, checks and writing.

**Lucas sequences · Can several index primes work together?** · [Joint signs](working-notes/lucas-frontier/sieve/joint-signs.md) · [Two ramified primes](working-notes/lucas-frontier/sieve/joint-quartic.md) · [One prime with no bound on the number of other factors](working-notes/lucas-frontier/sieve/odd-spectrum.md)

At 91 and 1729 the individual primes give no information in the doubling test. Taken together, their signs do. A different test handles 65 and an infinite family containing powers of 5. For odd coefficients with Q congruent to 5 or 7 modulo 8, the drafts cover both real and complex roots, with arbitrary exponents away from 2 and 3 under the stated index conditions. At 87211, one certificate accepts 1614 out of 1615 classes for **each** further prime. This fraction gives no density estimate for unrestricted indices.

![Three orbits at 91](working-notes/lucas-frontier/sieve/joint-signs.svg)

![Joint tests with four positions](working-notes/lucas-frontier/sieve/joint-quartic.svg)

![The odd component survives more factors](working-notes/lucas-frontier/sieve/odd-spectrum.svg)

**Lucas sequences · Repeating the descent** · [Depth four and a failed shortcut](working-notes/lucas-frontier/sieve/depth-four.md) · [A two-coordinate test at every depth](working-notes/lucas-frontier/sieve/torsion-signs.md)

Keeping the signs of both coordinates lets us reuse one linear test at every halving. The computer-assisted draft gives all even P and both root types at every positive power of 39 specified primes and at twice those powers. The list includes 643, 691 and 1579. Two computations agree on the rank certificates. Lean checks selected algebraic steps. The arithmetic arguments need review, and the proposed universal range remains 31–606. Ian Doxsee used Astra 6.3 extensively.

![Two ways to handle a local choice](working-notes/lucas-frontier/sieve/depth-four.svg)

![Two shared bits at 331](working-notes/lucas-frontier/sieve/torsion-signs.svg)

**Lucas sequences · The exact Fibonacci answer** · [Proof and Lean declarations](working-notes/lucas-frontier/sieve/fib-exact.md)

For a prime outside the discriminant appearing for the first time with odd exponent, the only positive Fibonacci exceptions are 1, 2, 5, 6 and 12. The Lean corollary specializes the existing theorem and checks every small index. Every squarefree index from 7 onward works.

![New Fibonacci primes through index 13](working-notes/lucas-frontier/sieve/fib-exact.svg)

**Lucas sequences · One index prime for a whole family** · [Odd coefficients](working-notes/lucas-frontier/sieve/odd-blocks.md) · [When four exactly divides Q](working-notes/lucas-frontier/sieve/dyadic-blocks.md)

For odd coefficients with Q congruent to 5 or 7 modulo 8, choose any finite set of primes above 3. The draft gives infinitely many choices of one extra prime. Include it and any subset of the set to arbitrary positive exponents, with optional single factors of 2 and 3. The same choice works for real and complex roots. A second argument uses independent characters at primes above two to handle other families, including every odd squarefree index with largest prime 6301 and its double when four exactly divides Q.

![The degree-eight example with prime 1217](working-notes/lucas-frontier/sieve/odd-blocks.svg)

![Pulling two independent classes back up the field tower](working-notes/lucas-frontier/sieve/dyadic-blocks.svg)

**Lucas sequences · When square ratios are impossible** · [Four edges](working-notes/lucas-frontier/sieve/edge-cycle.md) · [Binary lifts](working-notes/lucas-frontier/sieve/depth-three.md) · [Forcing ratios with finite primes](working-notes/lucas-frontier/sieve/polarization.md)

At depth exactly three a product of four sums gives a parity obstruction. The proof drafts allow several primes above two and identify unbounded families where the obstruction works, subject to the stated square-class conditions. Another draft strengthens a way to obtain those conditions. Lean checks the algebra of polarization. The number-field arguments await review. The proposed universal range remains 31–606. Ian Doxsee used Astra 6.3 extensively throughout this work.

![Why sign changes occur in pairs](working-notes/lucas-frontier/sieve/edge-cycle.svg)

![A parity contradiction at 19](working-notes/lucas-frontier/sieve/depth-three.svg)

![The two rotations used in polarization](working-notes/lucas-frontier/sieve/polarization.svg)

**Lucas sequences · One global test for all index shapes**

The [block argument](working-notes/lucas-frontier/sieve/block-dichotomy.md) gives equivalent formulations of the witness question for real and complex roots. At a first prime each conjugate factor has its own place of odd valuation. Grouping factors keeps those places distinct. This lets us work with a quartic over a larger field, or group all the way down to the field of the largest prime. The remaining task is to exclude the rational parameters that would yield a failure. [Lean checks](working-notes/lucas-frontier/sieve/BlockDichotomy.lean) cover the grouping and parity deductions under explicit arithmetic hypotheses.

![An odd valuation survives grouping conjugate factors.](working-notes/lucas-frontier/sieve/block-dichotomy.svg)

The [integer test](working-notes/lucas-frontier/sieve/block-scan.md) uses one variable. A negative Jacobi symbol certifies a witness, and a witness guarantees some negative test. No fixed finite list of parameters works uniformly for every recurrence. The proof drafts give a common question to attack across coefficient classes. The proposed universal range remains 31–606.

![The two possible outcomes over a complete period.](working-notes/lucas-frontier/sieve/block-scan.svg)

A [simultaneous congruence](working-notes/lucas-frontier/sieve/block-neighbors.md) explains why tests at primes dividing both sets of neighboring Lucas terms can miss a nonsquare for every choice of coefficients. Ian Doxsee used Astra 6.3 extensively.

![At 667 four neighboring Lucas terms see only square residues.](working-notes/lucas-frontier/sieve/block-neighbors.svg)

**Lucas sequences · A reflection that works across prime powers**

The [adaptive comparison](working-notes/lucas-frontier/sieve/adaptive-layer.md) changes the size of the shift when a fixed test loses information. At $N=Mq^e$ with $M>1$ odd and $q$ a prime larger than all prime factors of $M$, it excludes every prefix matching the inverse target for all sufficiently large $e$ depending on $M,q$. This gives the desired first prime of odd valuation at $N,2N$ for $Q\equiv2\bmod4$ and either root type under the usual coprimality and nondegeneracy assumptions. A separate separation argument can use a large power of any prime. The rank estimates and arithmetic application are proof drafts.

![Each reflected pair contributes zero to the parity count.](working-notes/lucas-frontier/sieve/adaptive-layer.svg)

For distinct odd primes $p<q$ with $pq>15$, [one system per larger prime](working-notes/lucas-frontier/sieve/inverse-projection.md) excludes the inverse target through **$q\le15001$**, covering 1,535,627 pairs. This extends the reach of the linear test. The two-prime Lucas conclusion already had a different argument.

![A single projected solution cannot serve two smaller primes.](working-notes/lucas-frontier/sieve/inverse-projection.svg)

The [character construction](working-notes/lucas-frontier/sieve/free-support.md) starts from any finite set of odd primes. Add two carefully chosen compulsory primes and impose a coefficient congruence. For real roots with even $P$ or $4\mid Q$, the resulting family allows every positive exponent on those odd primes and any power of two. The chosen primes and congruence depend on the set.

![Differences turn the chosen character into a constant.](working-notes/lucas-frontier/sieve/free-support.svg)

Lean checks the [nonzero correction](working-notes/lucas-frontier/sieve/correction-lean.md), the [period calculations](working-notes/lucas-frontier/sieve/period-lean.md) under their stated hypotheses and the [last reflection step](working-notes/lucas-frontier/sieve/AdaptiveReflection.lean). The entire Lucas implication remains outside these checks. Ian Doxsee used Astra 6.3 extensively.

![The change in a correction bit at 225 rules out both extremes.](working-notes/lucas-frontier/sieve/sieve-checks.svg)

**Lucas sequences · When three tests all go silent**

For one [explicit prime set](working-notes/lucas-frontier/sieve/cancellation.md) the first three starting multipliers keep every one of 147,456 interior grid candidates at every exponent of the repeated prime. Twenty comparisons starting at 5 reject all of them. With twelve more comparisons starting at 4, the grid positions have pairwise distinct vectors. This is a counterexample to a proposed shortcut. It supplies no counterexample to the Lucas witness conjecture.

![Changing the multiplier breaks a cancellation among 625 prime factors.](working-notes/lucas-frontier/sieve/cancellation.svg)

The [new Lean package](working-notes/lucas-frontier/sieve/grid-lean.md) proves that a full prefix always cancels at mixed odd conductors. It also checks how the squarefree base and single-prime grid tests imply the zero-target conclusion through arbitrary powers. Those input tests remain separate proof obligations.

![The full prefix cancels by filtering two primes at a time.](working-notes/lucas-frontier/sieve/grid-lean.svg)

The [two-prime argument](working-notes/lucas-frontier/sieve/short-directions.md) excludes the inverse target for several infinite families, including twin primes with product above 15. The [character argument](working-notes/lucas-frontier/sieve/three-anchors.md) uses earlier cyclotomic values at primes already in the index to certify whole families of higher indices. It includes the real-root example $P=2,Q=-625$ under explicit prime conditions. Both are proof drafts for review. Ian Doxsee used Astra 6.3 extensively.

![Two interval directions become small simultaneously.](working-notes/lucas-frontier/sieve/short-directions.svg)
![The three equations are inconsistent for all choices of exponents.](working-notes/lucas-frontier/sieve/three-anchors.svg)

**Lucas sequences · Why arbitrarily high powers can be easier**

For $N$ odd with at least two distinct prime divisors, the [grid argument](working-notes/lucas-frontier/sieve/grid.md) removes a repeated prime and tests the same cutoff one level down. Two different removals can pin down that cutoff completely. One removal leaves periodic tests in the exponent. For $Q\equiv2\bmod4$ this gives the proposed witness at $N,2N>30$ whenever the product of the distinct primes is at most 15001, including arbitrary positive powers of 3, 5, 7 and 103 together. The [Lean replay](working-notes/lucas-frontier/sieve/spacing-lean.md) checks the arithmetic correction and a congruence step. The exponent calculation is computer-assisted.

![The two ways to lower a conductor of 225 leave only extreme cutoffs.](working-notes/lucas-frontier/sieve/grid.svg)

A [two-prime criterion](working-notes/lucas-frontier/sieve/two-prime-separation.md) separates every pair of cells subject to size and binary rank conditions. A [gap theorem](working-notes/lucas-frontier/sieve/fold-gap.md) separates nearby cells when the largest prime repeats and the lower conductor separates every cell.

![Two labels can coincide at the large prime but separate at the original modulus.](working-notes/lucas-frontier/sieve/two-prime-separation.svg)
![A larger multiplier distinguishes a reflected pair.](working-notes/lucas-frontier/sieve/fold-gap.svg)

The [returning-prime test and descent calculations](working-notes/lucas-frontier/sieve/matched.md) extend the proposed range for all admissible Lucas sequences from 31–500 to **31–606**. These proof drafts rely on the earlier arithmetic and geometric arguments. Independent human review remains important. Ian Doxsee used Astra 6.3 extensively.

![The parity of the returning prime in the remaining sign cell.](working-notes/lucas-frontier/sieve/matched.svg)

**Lucas sequences · Can an interval sieve leave no room for a square?**

An angle can move through a whole interval without changing any sign. Treat that interval as one cell. For odd $N$ with at least two distinct prime factors, the [spacing theorem and verifier](working-notes/lucas-frontier/sieve/spacing.md) give a growing lower bound on the separation of surviving cells. Through $N=15001$ the exact comparisons distinguish every cell after identifying the two extreme cells. For $Q\equiv2\bmod4$ the target is absent on all 5,700 such conductors from 21 through 15,001. The draft thus gives witnesses at $N,2N$ in that class for both root types, including 1,373 conductors with repeated factors.

![Four tests eliminate every candidate at 35 for Q twice an odd integer.](working-notes/lucas-frontier/sieve/dyadic-target.svg)
![The spacing bound alone eliminates four neighbors of the reference at 35.](working-notes/lucas-frontier/sieve/spacing.svg)

The [sector calculation](working-notes/lucas-frontier/sieve/ternary.md) bounds candidates across the middle of the interval. [Exact shifts](working-notes/lucas-frontier/sieve/exact-shifts.md) restrict the remaining upper-end cases at two primes. [Local examples](working-notes/lucas-frontier/sieve/local-limits.md) show why global arithmetic is needed even if every sign cell can be distinguished.

![A translated test changes parity when the endpoint moves.](working-notes/lucas-frontier/sieve/ternary.svg)
![A short shift forces a divisibility condition.](working-notes/lucas-frontier/sieve/exact-shifts.svg)
![A nonsquare passes every prescribed local test but falls between consecutive squares.](working-notes/lucas-frontier/sieve/local-limits.svg)

These proof drafts and finite computations await independent review. The spacing theorem allows unbounded indices. The 26-row computation has a finite range. The all-coefficient range remains **31 through 500** in the drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with research and verification.

**Lucas sequences · Two ends of the interval and a first square ratio**

At $pq$ and $2pq$ above 30, take odd primes $p<q$ and assume $P$ is even or $4\mid Q$. The [first strip](working-notes/lucas-frontier/sieve/firststrip.md) proves a first prime divisor of odd valuation outside the discriminant when the sign cutoff lies strictly between 0 and $q$ and the prefix is nonempty. It works for every such pair, even when $q$ itself can return. The [opposite strip](working-notes/lucas-frontier/sieve/upperstrip.md) covers the short nonempty suffix for $p\equiv3,5\bmod8$. The notes give precise angle tests. The first also explains sampling at arbitrary exponents and projection from more prime factors.

![The moving multiplier detects a quadratic character.](working-notes/lucas-frontier/sieve/firststrip.svg)
![What remains when measured from the opposite end.](working-notes/lucas-frontier/sieve/upperstrip.svg)

At $3q$ and $6q$ the [odd-coefficient argument](working-notes/lucas-frontier/sieve/shifted3.md) compares two prefixes against a moving reference. A [counterexample at 85](working-notes/lucas-frontier/sieve/orbit-pq.md) explains why three doubling orbits alone cannot extend the earlier proof. [Lean checks](working-notes/lucas-frontier/sieve/switches-lean.md) cover the counterexample and derive threshold counts and the odd-list descent. The small tables at [five](working-notes/lucas-frontier/sieve/FirstStripFive.lean) and [seven](working-notes/lucas-frontier/sieve/FirstStripSeven.lean) have separate Lean proofs.

![Ranges for the two shifted sign tests.](working-notes/lucas-frontier/sieve/shifted3.svg)

At $p,2p$ with $Q\not\equiv2\bmod4$, the [simultaneous annihilator](working-notes/lucas-frontier/sieve/annihilator.md) and [five further certificates](working-notes/lucas-frontier/sieve/ratio-last.md) force the adjusted conjugate ratios to be squares under failure, for all 424 primes $17\le p<3000$. This removes a class-number assumption in that step for those primes. Ruling out failure needs further arguments. A [telescoping identity](working-notes/lucas-frontier/sieve/binary-tangent.md) supplies one ingredient of the second tangent calculation for an infinite family.

![At 277 the calculation descends to a cubic field.](working-notes/lucas-frontier/sieve/annihilator.svg)
![The types of certificates for all 424 primes.](working-notes/lucas-frontier/sieve/ratio-last.svg)
![The sum over a doubling orbit telescopes.](working-notes/lucas-frontier/sieve/binary-tangent.svg)

These are proof drafts, computations and partial formalizations. The all-coefficient witness range in the drafts remains **31 through 500**. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

**Lucas sequences · Every index from 31 through 500 in the proof drafts**

At **277 and 349** a known point had the very direction we hoped to exclude. [Subtracting its tangent](working-notes/lucas-frontier/sieve/curvature.md) exposes a second direction. Two implementations exclude it at both primes. The [odd-degree argument](working-notes/lucas-frontier/sieve/odd-bridge.md) also replaces two sextic field computations with cubic norm certificates. Together with earlier inputs and [sampling](working-notes/lucas-frontier/sieve/count_bases.py) this covers the entire interval for real and nonreal roots. The proofs still need independent mathematical review.

![A second tangent distinguishes the hypothetical point from a known one](working-notes/lucas-frontier/sieve/curvature.svg)

**A test for arbitrarily large primes.** At [three times a prime](working-notes/lucas-frontier/sieve/edge3.md), a missing witness would force successively larger powers of two into the same integer. The test works even when an old prime returns. It covers the stated interior angles at $3q,6q$ for even $P$ or $4\mid Q$. With [sampling](working-notes/lucas-frontier/sieve/edge3.md#5-unbounded-exponents-including-both-odd-coefficients), every coefficient parity is eligible at $2^e3^a q^b$ when $a\ge2,b\ge1,q\ge11$ prime. The condition on the sampled angle still matters.

![Successive tests at three times 47](working-notes/lucas-frontier/sieve/edge3.svg)

Lean verifies [both threshold inductions](working-notes/lucas-frontier/sieve/third-step.md), [projection to divisors](working-notes/lucas-frontier/sieve/levels-lean.md) and [why some complete periods always cancel](working-notes/lucas-frontier/sieve/unit-blocks.md). The arithmetic and geometric inputs remain paper proofs.

[Combining the shifted sign tests](working-notes/lucas-frontier/sieve/prime-signs.md) removes the angular bounds from the shallow prime-center arguments under odd ordinary class number. A [four-term cycle](working-notes/lucas-frontier/sieve/cycle.md) increases the rational obstruction at plus one from 24 to 34 of the 48 invertible classes modulo 144. In the separate all-coefficient criterion, inertness and full digit rank are still required.

![Alternating extrema in a cycle of four square roots](working-notes/lucas-frontier/sieve/cycle.svg)

[A triangle using the known square](working-notes/lucas-frontier/sieve/triangle.md) narrows that conditional criterion to 22 residual classes modulo 720. The general theorem for all indices above 30 remains open. Ian Doxsee used Astra 6.3 extensively for the proofs, code and exposition.

![Three-term test using the rational point](working-notes/lucas-frontier/sieve/triangle.svg)

**Lucas sequences · A proof for every sign cutoff and twelve new composite families**

The [two-mask theorem](working-notes/lucas-frontier/sieve/two-masks.md) detects every proper prefix of real signs at **every prime $p\ge5$**. Two tests suffice, selected by the number of factors of two in an interval length. For even $P$ or $4\mid Q$ it forces any failure at $p,2p$ into the two outermost angular intervals. For $4\parallel Q$ and $p\ge17$, odd ordinary class number now suffices for **both** signs of the discriminant. [Lean checks](working-notes/lucas-frontier/sieve/mask-lean.md) verify the arithmetic of both tests and part of the previous shallow argument.

![The cut chooses a pair of parity tests at 23](working-notes/lucas-frontier/sieve/two-masks.svg)

At [the shallow center minus one](working-notes/lucas-frontier/sieve/paired.md), a new powers-of-two argument excludes equal square classes at every prime $p\ge13$. Pairing a square root with its Frobenius conjugate fixes the same sign choice at every place above two.

![Each doubling eliminates one of the two lifts](working-notes/lucas-frontier/sieve/paired.svg)

The [opposite center](working-notes/lucas-frontier/sieve/plus.md) has the corresponding obstruction in **24 of 48** invertible classes modulo 144. Together the results give an [all-coefficient criterion](working-notes/lucas-frontier/sieve/plus.md#4-putting-the-centers-together) under explicit field and congruence hypotheses. For example it covers $2^a587^b$ for every $a\ge0,b\ge1$. A general proof at all prime indices remains open.

![The 24 residue classes in pairs of opposite signs](working-notes/lucas-frontier/sieve/plus.svg)

The [twelve new families](working-notes/lucas-frontier/sieve/twelve.md) complete the table of **108 odd squarefree composite supports from 21 through 499**. Each permits arbitrary positive exponents and any power of two. The [second implementation](working-notes/lucas-frontier/sieve/audit-twelve.md) agrees on all 48 curve cases. A [general criterion](working-notes/lucas-frontier/sieve/central-rank.md) explains when splitting primes can control the relevant class-group obstruction. With the second tangent above, the combined drafts cover **31 through 500**.

![A splitting prime distinguishes two classes at 145](working-notes/lucas-frontier/sieve/twelve.svg)

These are proof drafts for external review. The global arithmetic and geometric descent have not been formalized end to end. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks, writing and formalization.

**Lucas sequences · Reducing the index-31 question to squarefree indices**

The [proof draft at 45, 75, 90 and 150](working-notes/lucas-frontier/sieve/last-four.md) would close all four remaining exceptions to the reduction. Two implementations agree on all 18 local cases. [Lean](working-notes/lucas-frontier/sieve/PrimeBases.lean) verifies that, **given the listed arithmetic inputs**, a witness at every squarefree index above 30 for every admissible sequence is equivalent to a witness at every index above 30. For one fixed recurrence the squarefree tests must also include the supported samples of that recurrence. The infinite squarefree assertion remains open.

![Choosing a base for each index supported on 3 and 5](working-notes/lucas-frontier/sieve/last-four.svg)

[Moving the four branches](working-notes/lucas-frontier/sieve/gram.md) removes the residue restriction on the prime for even $P$ under inertness of two and full digit rank. Under these field assumptions the combined drafts now cover **all coefficients** at $2^a p^b$ for $p\ge17$, $a\ge2$ and $b\ge1$.

![Two overlap contradictions at 23](working-notes/lucas-frontier/sieve/gram.svg)

The [new ratio obstruction](working-notes/lucas-frontier/sieve/shallow.md) works for **every prime from 17 onward** at $v_2(1/z)=2$. It uses one global half. For $4\parallel Q$ at $p$ and $2p$ this drops the inertness assumption under full digit rank and also allows a stated range of rank deficiencies. For real roots odd ordinary class number suffices. Establishing the requisite square ratios at failure in full generality remains open.

![The last power detects the obstruction at 3511](working-notes/lucas-frontier/sieve/shallow.svg)

A [short recurrence for sign vectors](working-notes/lucas-frontier/sieve/short-kernel.md) also permits a deficient digit rank in some deep cases, including the two-prime conductor 299.

![Two consecutive zeros suffice in a space of dimension two at 299](working-notes/lucas-frontier/sieve/short-kernel.svg)

A [relative unit index argument](working-notes/lucas-frontier/sieve/orbit_index.md) reaches four odd factors at **1155, 1365, 1995 and 2145**, with arbitrary positive exponents on those primes and any power of two. A [second implementation](working-notes/lucas-frontier/sieve/audit-orbit_index.md) checks the ranks and all 20 curves. The index lemma permits more factors. The numerical conditions still need proof in general.

![Two triples of branch indices at 1155](working-notes/lucas-frontier/sieve/orbit_index.svg)

[Lean verification and limits](working-notes/lucas-frontier/sieve/orbit-lean.md) records the compiled symmetry, descent and trace lemmas. These are research drafts for external review. The arithmetic and geometric hypotheses have not been verified end to end. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, formalization, testing and writing.

**Lucas sequences · Two odd orbits and four remaining tests**

The [new descent](working-notes/lucas-frontier/sieve/orbits.md) gives proof drafts at **163, 397 and 491**, including all powers of each prime times arbitrary powers of two. With the second tangent the prime families cover **all 89 primes from 17 through 499** for both real and nonreal roots. The key change is to compare conjugates and arrange the branches in two odd orbits. This makes the comparison available again after every halving. See the [second implementation and limitations](working-notes/lucas-frontier/sieve/orbit-audit.md).

![The two cycles of length three at 163](working-notes/lucas-frontier/sieve/orbits.svg)

A [symbolic calculation](working-notes/lucas-frontier/sieve/one-unit.md) replaces one final binary test with a single trace identity for every prime $p\ge17$. The full application still requires the stated unit, splitting and coefficient conditions. The same method works in 120 residue classes modulo 385 at the even centers.

![Real signs and the trace give incompatible parities](working-notes/lucas-frontier/sieve/one-unit.svg)

The [composite proof draft](working-notes/lucas-frontier/sieve/composite-halves.md) covers **96 of the 108 odd squarefree composite conductors from 21 through 499**, including 81 pairs and 15 triples. Each allows arbitrary positive exponents on those odd primes and any power of two.

![At 55 a returning prime cancels from the ratios](working-notes/lucas-frontier/sieve/composite-halves.svg)

In particular 21 gives 63 and 147. The [Lean reduction](working-notes/lucas-frontier/sieve/PrimeBases.lean) now leaves all squarefree indices above 30 together with 45, 75, 90 and 150, conditional on the earlier bases and 21. [Integral halving in Lean](working-notes/lucas-frontier/sieve/halving-lean.md) checks the elliptic iteration and synchronization from explicit hypotheses. The global arithmetic and higher-genus arguments still need external review and formalization.

![Two of the six tests follow from 21](working-notes/lucas-frontier/sieve/after21.svg)

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, programming, formalization and writing.

**Lucas sequences · Four conjugates and descent at two**

The [new draft](working-notes/lucas-frontier/sieve/half.md) uses one binary calculation to treat every admissible recurrence at once. For **84 of the 89 primes from 17 through 499**, it gives a new prime of odd valuation outside the discriminant at every $2^a p^b$ with $a\ge0,b\ge1$. The same first four conjugates suffice throughout these Lucas cases. Two independent [implementations](working-notes/lucas-frontier/sieve/rational_halves.py) [agree](working-notes/lucas-frontier/sieve/audit_rational_halves.py). The five gaps are failures of a class number hypothesis. The general criterion still needs a proof or replacement beyond the tested cases.

![Coverage by prime, including five open cases](working-notes/lucas-frontier/sieve/prime-position.svg)

The [Lean checks](working-notes/lucas-frontier/sieve/conjugates-lean.md) cover the four-conjugate construction and the local digit identity, including nonunits. The global descent and its computational certificates remain paper and code arguments.

![Halving reduces the local depth to one](working-notes/lucas-frontier/sieve/half.svg)

At 13 a [second proof](working-notes/lucas-frontier/sieve/thirteen.md) uses elliptic curves at 7. Both calculations isolate $(P,Q)=(\pm1,2)$ at index 13 as the only exception in the entire $2^a13^b$ family with $b\ge1$. This gives 26, 169 and 338. The [conditional Lean reduction](working-notes/lucas-frontier/sieve/PrimeBases.lean) now leaves all squarefree indices above 30 and just **45, 63, 75, 90, 147, 150**. See [output](working-notes/lucas-frontier/sieve/prime-bases-lean.txt).

![A second calculation at 13 finds the exceptional rational parameter](working-notes/lucas-frontier/sieve/thirteen.svg)

Separately, [one unrestricted prime](working-notes/lucas-frontier/sieve/large-prime-rotation.md) gives a complementary asymptotic criterion for returning primes with complex roots. Under the stated inversion hypothesis the largest prime in the odd part of the first index can be arbitrarily large if the product of the next three is at most $q^{1/12}$.

![The rotation calculation when two progressions align](working-notes/lucas-frontier/sieve/large-prime-rotation.svg)

All these results are drafts for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization, verification and writing.

**Lucas sequences · The first universal index and eight remaining tests**

[Which positions work for every sequence?](working-notes/lucas-frontier/sieve/through-thirty.md) The new computer-assisted proofs put **11** first. The witness prime may depend on the sequence and index. It must be new, avoid the discriminant and have odd multiplicity. The claims apply to both signs of the discriminant. [Lean verifies counterexamples](working-notes/lucas-frontier/sieve/low-failures.md) at all ten earlier positions and at six more, including 30. Ian Doxsee used Astra 6.3 extensively.

![Status of all indices through 30.](working-notes/lucas-frontier/sieve/through-thirty.svg)
![At 30 the Pell sequence acquires a new prime with even valuation.](working-notes/lucas-frontier/sieve/low-failures.svg)

[Eleven and twenty-two](working-notes/lucas-frontier/sieve/first-eleven.md) use four conjugate factors. That trick also handles [17, 19, 23, 25, 29 and their doubles](working-notes/lucas-frontier/sieve/more-covers.md), with [one extra calculation at 23 and 46](working-notes/lucas-frontier/sieve/twice23.md).

![At 11 a single residue neighborhood needs one more digit.](working-notes/lucas-frontier/sieve/first-eleven.svg)
![The three elliptic ranks for five conductors.](working-notes/lucas-frontier/sieve/more-covers.svg)
![The extra computation at 23 leaves a parameter ruled out by coprimality.](working-notes/lucas-frontier/sieve/twice23.svg)

[27 and 54](working-notes/lucas-frontier/sieve/twenty-seven.md) need special care at the prime three. [49 and 98](working-notes/lucas-frontier/sieve/forty-nine.md) use a number field of degree 21. Each pair controls infinitely many indices.

![Six neighborhoods at five for conductor 27.](working-notes/lucas-frontier/sieve/twenty-seven.svg)
![Four neighborhoods at three for conductor 49.](working-notes/lucas-frontier/sieve/forty-nine.svg)

Together these [reduce twenty additional tests to eight](working-notes/lucas-frontier/sieve/through-thirty.md#what-remains-for-the-target-above-30). The infinite squarefree question remains open. [Lean checks the reduction](working-notes/lucas-frontier/sieve/PrimeBases.lean) with the arithmetic proofs as hypotheses. These drafts await independent review.

![Eight exceptional test positions remain.](working-notes/lucas-frontier/sieve/remaining-eight.svg)

**Returning primes.** [Independent dilates](working-notes/lucas-frontier/sieve/many-directions.md) generalize the symmetry test to multiplicative subgroups. The [uniform version](working-notes/lucas-frontier/sieve/growing-directions.md) allows the number of directions to grow with the prime, subject to the stated size and arithmetic conditions.

![Three directions depend on only two coordinates.](working-notes/lucas-frontier/sieve/many-directions.svg)
![How intersecting conditions lowers the dimension.](working-notes/lucas-frontier/sieve/growing-directions.svg)

**Lucas sequences · Eight universal positions and a symmetry test**

[The theorem draft and audit](working-notes/lucas-frontier/sieve/universal.md) give a first prime divisor outside the discriminant with odd valuation at **28, 32, 36, 40, 44, 48, 52 and 60** for every admissible pair of integer coefficients, with either sign of the discriminant. Each base gives an infinite family. The [Lean reduction](working-notes/lucas-frontier/sieve/EightIndices.lean) assumes these eight statements and reduces the all-indices goal above 30 to squarefree indices above 30 and twenty further tests. The arithmetic proofs are computer-assisted drafts awaiting independent review. Ian Doxsee used Astra 6.3 extensively.

![Eight bases and a sample lifting 44 to 968.](working-notes/lucas-frontier/sieve/universal.svg)

[The two new positions](working-notes/lucas-frontier/sieve/two-primes.md) use four elliptic curves over two real cyclotomic fields. At 52 the first base-three digit alone leaves one case.

![Eleven tangent tests succeed immediately. One needs a second digit.](working-notes/lucas-frontier/sieve/two-primes.svg)

The [second descent at 36](working-notes/lucas-frontier/sieve/descent36.md) and the [height and numerator audit](working-notes/lucas-frontier/sieve/height-audit.md) give alternative checks at 28, 36 and 48.

![Two possible sign patterns in the descent at 36.](working-notes/lucas-frontier/sieve/descent36.svg)

[Two of seven twists](working-notes/lucas-frontier/sieve/fewer-twists.md) at 40 and 60 can be dropped. [One obstruction at every 12p](working-notes/lucas-frontier/sieve/quarter-12p.md) extends the sign calculation under explicit parity and valuation conditions.

![One unit rules out a split sign pattern at 60.](working-notes/lucas-frontier/sieve/fewer-twists.svg)
![The parity test at 12 times five.](working-notes/lucas-frontier/sieve/quarter-12p.svg)

For a prime $q$ first dividing at $H=2^c h$ with $h\ge5$ odd and nonreal characteristic roots, the [mixed difference argument](working-notes/lucas-frontier/sieve/symmetry.md) shows that a failure at any $Hq^b$, $b\ge1$, requires at least $\log_2((q+1)/2)$ missing sine-signature dimensions for sufficiently large $q$. It gives a separate criterion requiring no signature computation. [An alternative using progressions](working-notes/lucas-frontier/sieve/agreement.md) gives stronger bounds outside a small exceptional set. Neither result resolves unrestricted eventuality.

![Two ways of pairing the corners of a mixed difference.](working-notes/lucas-frontier/sieve/symmetry.svg)
![Assigning four primes to four boundary terms.](working-notes/lucas-frontier/sieve/agreement.svg)

**Lucas sequences · When the primes in the index can change**

A witness is a prime outside the discriminant that first appears at index $n$ and divides the term an odd number of times. Take coprime nonzero integer coefficients $P,Q$ in $U_{k+2}=PU_{k+1}-QU_k$, with $U_0=0,U_1=1$ and nontorsion root ratio. These are **proof drafts for independent review**. Ian Doxsee used Astra 6.3 extensively.

| Roots | Indices guaranteed a witness in the drafts | What still depends on the sequence |
|---|---|---|
| Real | [Every sufficiently large $2^b p^a$](working-notes/lucas-frontier/sieve/twisted-prime.md) with odd prime $p$, $a\ge1$, $b\ge0$, for all sufficiently large $\lvert P\rvert$ at fixed $Q$ | The threshold on the index depends on the sequence |
| Real | [Every sufficiently large index with each prime exponent at least three](working-notes/lucas-frontier/sieve/balanced-pade.md), and more generally $n/\operatorname{rad}(n)\ge C\varphi(\operatorname{rad}(n))$ | $C$ and the threshold depend on the sequence |
| Complex | [Every prime power $N$ and its double](working-notes/lucas-frontier/sieve/linear.md) when $N>13Q/2$ | Sharp uniform coefficient in this paired statement |
| Complex | [Every $n=2^b p^a$](working-notes/lucas-frontier/sieve/mixed-binary.md) above $13Q$, for any odd prime $p$, $a\ge1$, $b\ge0$ | Explicit bound in $Q$ |
| Either | [Every $4p$](working-notes/lucas-frontier/sieve/four-prime.md) with prime $p\ge5$ if $Q\equiv2\pmod4$ | No further threshold |
| Either | [All sufficiently large $2^b p^a t$ with a dominant exponent](working-notes/lucas-frontier/sieve/large-layer.md), for example $p=3$ and odd $t<3^{(a-3)/3}$ prime to 3 | One threshold per sequence for the stated range |
| Either | [Odd parts passing a bounded sign test](working-notes/lucas-frontier/sieve/moving.md), with its coefficient and sampling conditions | Threshold depends on sequence and test weight |

**One moving prime with arbitrary exponents.** For $U_n=5^n-4^n$, the [root-of-unity argument](working-notes/lucas-frontier/sieve/twisted-prime.md) gives witnesses for every sufficiently large $n=2^b3^c5^d p^a$ with $p>5$ prime. For $(P,Q)=(7,12),(13,32),(21,4),(23,128),(14,45)$ it gives all sufficiently large $2^b3^c p^a$ with $p>3$. The underlying criterion also gives some [two-prime examples](working-notes/lucas-frontier/sieve/twisted-prime.md#5-two-moving-primes) with restrictions on one prime.

![Splitting degree twelve into two factors of degree six.](working-notes/lucas-frontier/sieve/twisted-prime.svg)

For real roots the [Padé argument](working-notes/lucas-frontier/sieve/balanced-pade.md) compares a putative square root in the real numbers and at primes dividing a fixed integer. At least one sign gets enough weight to force a contradiction. This leaves general prime squares open.

![Two ways to group the real and 3-adic signs.](working-notes/lucas-frontier/sieve/balanced-pade.svg)

The [explicit height estimate](working-notes/lucas-frontier/sieve/height-gap.md) gives a second test for square values, uniform over number fields. For a cyclotomic polynomial of degree $d$, the proposed upper bound on height times squared gap has improved from $200d$ to $3d$.

![Halving the gap from an even split quadruples the required height per degree.](working-notes/lucas-frontier/sieve/height-gap.svg)

**All positive exponents on most prime sets.** [The latest proof draft](working-notes/lucas-frontier/sieve/all-supports.md) counts a set of primes as bad if even one choice of positive exponents lacks a witness. Ordered by the product of their primes, almost all sets pass for **every** exponent choice, including exponent one. The argument allows real and complex roots and even [a growing range of coefficients](working-notes/lucas-frontier/sieve/all-supports.md#7-the-coefficients-may-vary-too). It leaves open whether infinitely many sets fail for a fixed sequence.

![At indices 30, 60 and 90 the same prime set produces different answers.](working-notes/lucas-frontier/sieve/all-supports.svg)

For [sets of a fixed number of primes](working-notes/lucas-frontier/sieve/few-supports.md), a separate count gives a power saving. For example, among $p\le X$ the proposed number of primes failing at any $p^a$ is $O_\epsilon(X^{100/161+\epsilon})$ for each fixed sequence. A reciprocal sum converges even for a slowly growing number of distinct primes.

![Choosing which primes to vary in the two-prime bound.](working-notes/lucas-frontier/sieve/few-supports.svg)

**Choosing a prime before its cofactor.** For almost every prime $p$, the [moving-prime draft](working-notes/lucas-frontier/sieve/moving-prime.md) covers every $p^a M$ with $a\ge1$, $M$ odd and the product of its distinct primes at most $p^{0.09}$. For even $M$, only $a=2$ still needs a bound on the power of two at that scale.

![The three different tests for the exponent of the moving prime.](working-notes/lucas-frontier/sieve/moving-prime.svg)

**Every index from five onward.** For coprime $P,Q$ with $P^2>4Q$ and $Q$ the square of twice an odd integer, [a proof draft using intermediate Lehmer terms](working-notes/lucas-frontier/sieve/lehmer-even.md) gives a new prime of odd valuation outside the discriminant at every $n\ge5$. The example shows why four can fail.

![The intermediate terms between the Lucas terms for P equal to 19 and Q equal to 36.](working-notes/lucas-frontier/sieve/lehmer-even.svg)

**Complete Lean proof of the height bound.** For a polynomial of degree $d$ with constant term one, all roots on the unit circle and some root of odd multiplicity, a square value in a number field requires $H\eta^2\le3d$. The [full theorem](working-notes/lucas-frontier/sieve/gap-theorem.md) includes the more general inequality. Its proof combines [the product formula](working-notes/lucas-frontier/sieve/gap-lean.md), [finite-place estimates](working-notes/lucas-frontier/sieve/gap-branch.md), [polynomial construction](working-notes/lucas-frontier/sieve/gap-build.md) and a mean-square estimate. Applications to Lucas sequences still require their own arguments.

![Constructing the approximation by matching coefficient lists.](working-notes/lucas-frontier/sieve/gap-build.svg)

![Removing coefficients one at a time in the mean-square estimate.](working-notes/lucas-frontier/sieve/gap-theorem.svg)


![An example of the height split across two places.](working-notes/lucas-frontier/sieve/gap-lean.svg)

![Choosing the sign at the prime two when both candidates agree modulo two.](working-notes/lucas-frontier/sieve/gap-branch.svg)

**Odd prime powers for an even first coefficient.** With real roots, $4\mid P$ and $Q$ an odd square, the [quarter-interval draft](working-notes/lucas-frontier/sieve/quarter-lift.md) gives a witness at every odd prime power greater than three. It uses four tests to force one more base-five digit at a time.

![Two tests force the next base-five digit to vanish.](working-notes/lucas-frontier/sieve/quarter-lift.svg)

**A stronger obstruction at two primes.** The [Frobenius calculation](working-notes/lucas-frontier/sieve/frobenius-lift.md) rules out longer square relations between conjugates. At $p^2$ or $pq$ a failure in the remaining real cases would force class-group 2-rank at least a constant times $(\log n)^2/\log\log n$ for large $n$. This is a necessary condition. The required upper bound is open.

![Separating a sparse product into short intervals.](working-notes/lucas-frontier/sieve/frobenius-lift.svg)

**Complex roots with a large repeated part.** Write $m$ for the product of the distinct primes of $n$. With at least two odd prime factors, largest prime $q$ sufficiently large, and $n/m\ge C(P,Q)\varphi(m)$, [the quartic argument](working-notes/lucas-frontier/sieve/quartic-return.md) forces $q\equiv-1\bmod24$ at any failure. An [odd-degree sign test](working-notes/lucas-frontier/sieve/odd-return.md) excludes more cases under explicit hypotheses.

![How four local signs force a strict majority.](working-notes/lucas-frontier/sieve/quartic-return.svg)

![Two small sign matrices illustrate the additional test.](working-notes/lucas-frontier/sieve/odd-return.svg)

**Squarefree indices.** For real roots and $Q=\pm8a^2$ or $Q=\pm16a^2$ with $a$ odd, [two coprime factors](working-notes/lucas-frontier/sieve/squarefree-signs.md) give a witness at **every odd squarefree composite** index. This includes all products $pq$ of distinct odd primes. The draft also covers $v_2(Q)=2$, certain prime indices and some even indices.

![How reducing the two factors modulo eight rules out a square.](working-notes/lucas-frontier/sieve/squarefree-signs.svg)

**Repeated factors.** The [mixed-index proof](working-notes/lucas-frontier/sieve/mixed-signs.md) covers every odd squareful index with at least two distinct primes when $Q=-2^b$, $b\ge2$. It extends to negative squares with specified prime divisors and has a separate even-index test.

![The local and real estimates at index 75 give incompatible bounds.](working-notes/lucas-frontier/sieve/mixed-signs.svg)

**Matching the signs of square roots.** A [test at the coefficient primes](working-notes/lucas-frontier/sieve/branch-signs.md) works even for some nearly equal integer roots. An [extension to irrational roots](working-notes/lucas-frontier/sieve/negative-signs.md) covers every odd prime power with exponent at least two when $Q=-2^b$, $b\ge2$ and $P>0$ with $P-Q\not\equiv-1\bmod8$. The notes give additional families and explain how the signs can split.

![When the roots are 21 and 20 the primes 3 and 7 must agree.](working-notes/lucas-frontier/sieve/branch-signs.svg)

![Matching one sign at the real place and at two.](working-notes/lucas-frontier/sieve/negative-signs.svg)

**Cube-full indices.** The [auxiliary-prime proof](working-notes/lucas-frontier/sieve/missing-characters.md) gives eventual witnesses for complex roots when $PQ$ is even or $9\mid n$, with every index prime appearing at least three times. Together with the earlier real-root result, that leaves the complex case with both coefficients odd and $3\nmid n$ for this index family.

![Independent signs from the first negative positions of sine functions.](working-notes/lucas-frontier/sieve/missing-characters.svg)

A separate [analysis of sign orbits](working-notes/lucas-frontier/sieve/orbit-rank.md) shows how few square relations could survive at a complex return and gives a test for the remaining coefficients.

![The seven nonzero linear forms in three dimensions and their possible orbits.](working-notes/lucas-frontier/sieve/orbit-rank.svg)

**Two elementary tests.** [Short periods](working-notes/lucas-frontier/sieve/signature-periods.md) give independent unit signatures of rank $\gg q^{3/5}/(\log q)^{2/5}$, lowering the repeated part needed for the complex-root result. For real roots with $4\mid Q$ and $Q\equiv\pm2\bmod5$, the [modulo five test](working-notes/lucas-frontier/sieve/squarefree-signs.md) gives every $p^a>3$ with $p\equiv3\bmod4$. Both are proof drafts.

![Two short periods in the signature matrix.](working-notes/lucas-frontier/sieve/signature-periods.svg)

**Complex roots and odd coefficients.** In the remaining cube-full case a counterexample would need [many missing unit signatures](working-notes/lucas-frontier/sieve/jump-rank.md). For the largest index prime $q$, the deficiency would be at least a constant times $q^{1/3}$ for large $q$. At the cube alone, the number of additional missing dimensions would be at least a constant times $q^{4/3}$. This is a necessary condition in a proof draft. The required upper bound remains open here.

![Four rows distinguished by jumps in the sign pattern.](working-notes/lucas-frontier/sieve/jump-rank.svg)

![A sign change that cannot be explained by the lower level.](working-notes/lucas-frontier/sieve/jump-layer.svg)

**Lean application to prime powers.** [The checked geometric-sum theorem](working-notes/lucas-frontier/sieve/gap-power.md) handles both signs and all lengths over number fields. For a positive height and weight gap, one cutoff in the exponent suffices for all prime bases. It proves nonsquareness of the factors. First occurrence still needs an arithmetic argument.

![The degree is one less than the length, giving a strict inequality even at the threshold.](working-notes/lucas-frontier/sieve/gap-power.svg)

**How many index patterns matter?** [A Lean-checked reduction](working-notes/lucas-frontier/sieve/index-reduction.md) shows that a universal cutoff of 30 is equivalent to covering every squarefree index above 30 and just 28 additional indices, each over all admissible coefficients. Sampling preserves the witness and changes the coefficients. The cutoff itself remains conjectural.

![Sampling every third term changes the index and coefficients but preserves the new part.](working-notes/lucas-frontier/sieve/index-reduction.svg)

**A shared proof for both root types.** The [neighboring-index argument](working-notes/lucas-frontier/sieve/four-complex.md) covers every odd squarefree $m$ with at least two prime factors. It gives witnesses at $m,2m$ if $Q\equiv4\bmod8$, and at $4m$ if $Q\equiv2\bmod4$. This proof draft has no size cutoff.

![The signs at indices 5 and 6 contradict the required sign reversal.](working-notes/lucas-frontier/sieve/four-complex.svg)

**What remains after sampling?** [New Lean equivalences](working-notes/lucas-frontier/sieve/support-tail.md) separate the fixed-sequence question from the uniform cutoff conjecture. Even with eventual results for every fixed sample and every fixed prime set, one must still exclude failures where the sampling step and the squarefree index grow together.

![Prime squares move both the step and the squarefree index.](working-notes/lucas-frontier/sieve/support-tail.svg)

**Partial results at 32 and 48.** [Elliptic descent](working-notes/lucas-frontier/sieve/lowpowers.md) gives a witness at 32 for even $Q$ and at 48 unless $24\mid Q$. The argument covers both root types. The three ranks are checked by hand and with PARI/GP. Neither index is fully resolved.

![The two remaining conditions on the recurrence coefficient cannot both occur.](working-notes/lucas-frontier/sieve/lowpowers.svg)

**Testing all divisors together.** [An explicit radical inequality](working-notes/lucas-frontier/sieve/radical-budget.md) uses $U_mV_m=U_{2m}$ to track new primes occurring exactly once. The inequality is unconditional. Under rational $abc$ the draft gives a single eventual bound across all coefficient pairs when $\varphi(n)/n$ is bounded below. The argument for unrestricted indices requires a stronger rate.

![The divisors of 30 in the Pell sequence.](working-notes/lucas-frontier/sieve/radical-budget.svg)

**Multiple first divisors.** The [Lehmer argument](working-notes/lucas-frontier/sieve/many-witnesses.md) gives at least two new odd-valuation primes at every odd squarefree composite index when $Q=16a^2$ with $a$ odd. Both root types work. Further samples can give arbitrarily many witnesses as the sequence varies. The [Lean checks](working-notes/lucas-frontier/sieve/four-neighbors.md) cover the neighboring-index contradiction and sampling step of the earlier Lucas argument, assuming the arithmetic tests.

![Orders 15 and 30 supply distinct primes 89 and 59 at index 15.](working-notes/lucas-frontier/sieve/many-witnesses.svg)

**A test for real roots.** Fix $Q$ with $v_2(Q)=3$, or $v_2(Q)=4$ and $Q/16\not\equiv5\bmod8$. The [discriminant test](working-notes/lucas-frontier/sieve/discriminant-split.md) gives witnesses simultaneously at every odd squarefree index greater than one for a density-one set of eligible $P$. The draft also covers powers of primes congruent to three modulo four for a wider range of $Q$.

![A discriminant prime rules out the last candidate for P equal to 17 and Q equal to 56.](working-notes/lucas-frontier/sieve/discriminant-split.svg)

**A test for complex roots.** For a prime $q$ first appearing at $H$, the [angle argument](working-notes/lucas-frontier/sieve/divisor-angle.md) bounds the possible failing exponents in $Hq^b$ under explicit congruence and divisor conditions. For instance it gives witnesses at every $25\cdot199^b$ with $b\ge1$ when $(P,Q)=(1,8)$.

![An angle leaves the required quadrant at the third divisor.](working-notes/lucas-frontier/sieve/divisor-angle.svg)

**When seven first appears at four.** For either parity of each coefficient with complex roots, the [exponent bound](working-notes/lucas-frontier/sieve/divisor-angle.md#a-case-independent-of-coefficient-parity) leaves only finitely many possible failures at $4\cdot7^b$ if seven first occurs at four outside the discriminant. For $(P,Q)=(11,113)$ the argument rules out all failures there for $b\ge1$.

![The allowed size of the sine drops sevenfold at each step.](working-notes/lucas-frontier/sieve/angle-chain.svg)

**Real roots and a prime power $Q\ge64$.** [Opposite signs](working-notes/lucas-frontier/sieve/opposite.md) and [three positive roots](working-notes/lucas-frontier/sieve/three-roots.md) cover sufficiently large odd indices where every prime occurs at least twice, apart from possible powers of a single prime congruent to three modulo four. The first draft uses cancellation at the two real embeddings. The second forces a local sign match and includes explicit bounds for some squarefree indices. Both are proof drafts for review.

![Opposite signs at two real embeddings cancel. ](working-notes/lucas-frontier/sieve/opposite.svg)

![At least one of three signs must match. ](working-notes/lucas-frontier/sieve/three-roots.svg)

**Returning primes with complex roots.** [The integer part of a returning angle](working-notes/lucas-frontier/sieve/return-digits.md) uses signs from both Lucas sequences at several strides to bound the exponent in $Hq^b$. Its sufficient tests depend on the earlier index $H$ and the prime $q$. The counts in the figure compare finite tests on candidate pairs.

![Coverage of the returning-angle tests on a finite list.](working-notes/lucas-frontier/sieve/return-digits.svg)

**Lean verification of local tests.** [One cyclotomic integer, two residue tests](working-notes/lucas-frontier/sieve/cyclotomic-chain.md) proves the mod-eight calculation and neighboring-index residues under explicit hypotheses. Deriving all the hypotheses from a missing witness remains open in Lean.

![The factor at index 21 tested modulo 8 and 17.](working-notes/lucas-frontier/sieve/cyclotomic-chain.svg)

**A limitation of finite tests.** [One more prime can change the answer](working-notes/lucas-frontier/sieve/finite-tests.md) constructs complex-root sequences passing any fixed finite list of local square tests and any finite number of the indicated angular tests. A further prime proves that all the returning indices in the example have witnesses. The coefficients vary with the tests.

![A repeating angle keeps the jump nonzero.](working-notes/lucas-frontier/sieve/finite-tests.svg)

**An infinite set of index primes for every sequence.** [The three-cycle argument](working-notes/lucas-frontier/sieve/three-cycle.md) treats any fixed finite family of coprime nondegenerate Lucas sequences, including mixtures of real and complex roots. A common positive-density set of primes works for every nonempty product, with unrestricted exponents, even after multiplying by any member of a prescribed finite list. The density may be small. The proof draft includes an explicit example with $P=1,Q=2$.

![Two prime tests cover every position in a three-step cycle.](working-notes/lucas-frontier/sieve/three-cycle.svg)

**Keeping prescribed residue classes available.** [A strengthening of the three-cycle theorem](working-notes/lucas-frontier/sieve/free-residues.md) gives a single set of index primes meeting every reduced class modulo any preselected integer, with arbitrary products across the classes. The proof draft also preserves the usual proportions of splitting types in any preselected finite Galois extension.

![Eight admissible primes represent all coprime classes modulo 30.](working-notes/lucas-frontier/sieve/free-residues.svg)

**One set of primes, every product.** [The odd-orbit argument](working-notes/lucas-frontier/sieve/odd-orbit.md) gives a proof draft for both real and complex roots. Fix one coefficient, a finite set of required primes and a target prime density below one. For almost every coprime choice of the other coefficient, a prime set exceeding that density and containing the required primes works for **every** product above two with arbitrary exponents. The set can depend on the sequence. [Lean](working-notes/lucas-frontier/sieve/OddOrbit.lean) verifies the abstract difference argument.

![Adding a new prime preserves variation on a three-position cycle.](working-notes/lucas-frontier/sieve/odd-orbit.svg)

**The index picks the test prime.** [Inert primes in the companion sequence](working-notes/lucas-frontier/sieve/inert-ladder.md) cover every odd squareful index above one for $(233,64)$. For $(1,6)$ the local test and the earlier linear bound together cover $p^k$ and $2p^k$ for every odd prime $p$ and every $k\ge1$.

![The index selects a companion term and an inert prime.](working-notes/lucas-frontier/sieve/inert-ladder.svg)

**A conditional witness theorem in Lean.** [From character rows to a first divisor](working-notes/lucas-frontier/sieve/orbit-witness.md) formalizes the quotient, the elimination of old factors and the transfer to the original sequence under explicit arithmetic inputs. The construction of the rows still requires a paper argument.

![Two equal quotient characters rule out a factor of eleven times a square.](working-notes/lucas-frontier/sieve/orbit-witness.svg)

**Independent exponents at 2, 3 and 5.** A [finite certificate](working-notes/lucas-frontier/sieve/signed-cycle.md) for $(P,Q)=(1,2)$ gives a witness at $2^a3^b5^cN$ for every $a,b,c\ge0$ and every nonempty product of primes from an explicit set starting at 479. Repetitions in $N$ are allowed.

![The negative residue correction compared with the possible vectors.](working-notes/lucas-frontier/sieve/signed-cycle.svg)

**A complete Lean proof for both root types.** [Four tests for a congruence family](working-notes/lucas-frontier/sieve/orbit-family.md) give a first prime of odd valuation outside the discriminant at every $n>2$ supported on the eligible primes. These include $2,3,5,11$ and infinitely many others. The theorem requires $Q\equiv54990P^2\bmod126281681$ and coprimality.

![At index 55 the same tests give witnesses for two different root types.](working-notes/lucas-frontier/sieve/orbit-family.svg)

**No coefficient bound at a power of two times an odd prime.** For $Q\equiv2\bmod4$ the [proof draft](working-notes/lucas-frontier/sieve/binary-prime.md) covers every $2^b p$ with $b\ge3$ and $p$ odd prime for either sign of the discriminant. Together with earlier work this covers every index above 30 having at most one distinct odd prime factor in this coefficient class.

![Two tests at 136 require incompatible parities.](working-notes/lucas-frontier/sieve/binary-prime.svg)

**Every product in four classes modulo seven.** A [finite calculation and proof](working-notes/lucas-frontier/sieve/states.md) for $(33,128)$ cover every $n>2$ except 3 when its prime divisors are all $2,3,4,5\bmod7$. For $(1,6)$ the same method isolates the possible old prime and covers all products in those classes with largest prime at most 5000 except 8, again for $n>2$.

![The calculation at index 2200 distinguishes both signs of a square.](working-notes/lucas-frontier/sieve/states.svg)

**Four directions at squareful indices.** For $Q\equiv2\bmod4$ the [new argument](working-notes/lucas-frontier/sieve/squareful.md) excludes both signs of a square at every $2^b N$ when $N$ is odd, has at least two distinct prime factors and each occurs at least twice. This gives a witness except for a possible returning prime. Lean checks the two final contradictions.

![The first sign row forces incompatible entries in the second.](working-notes/lucas-frontier/sieve/squareful.svg)

**The threshold 30 on six prime bases.** The [finite certificate](working-notes/lucas-frontier/sieve/deep-digits.md) for $Q\equiv2\bmod4$ covers every $n>30$ with all prime factors at most 13, with no exponent bound. A separate comparison covers every $31\le n\le20000$.

![Long blocks allow a finite check of unbounded exponents.](working-notes/lucas-frontier/sieve/deep-digits.svg)

**A large power of two.** For $Q\equiv2\bmod4$ and $m$ odd with at least two distinct prime factors, the [block proof](working-notes/lucas-frontier/sieve/binary-support.md) covers $2^b m$ whenever $2^b\ge16\operatorname{rad}(m)^2$. For squareful $m$, $2^b\ge8\operatorname{rad}(m)$ suffices.

![A block boundary forces an even count while one divisor requires odd parity.](working-notes/lucas-frontier/sieve/binary-support.svg)

**Powers of three times a prime.** The [cubic trace argument](working-notes/lucas-frontier/sieve/cube-trace.md) for complex roots and $Q\equiv2\bmod4$ covers $3^a q$ and $2\cdot3^a q$ whenever $a\ge3$ and the prime $q>3$ is neither $1$ nor $-1$ modulo $3^{a-1}$.

![Four possible sign patterns at conductor 27.](working-notes/lucas-frontier/sieve/cube-trace.svg)

**Three and a second odd prime.** For coprime nonzero $P,Q$ with $P^2<4Q$ and $Q\equiv2\bmod4$, the [paired comparison](working-notes/lucas-frontier/sieve/paired-27.md) completes the proposed proof for $3^a q^b$ and $2\cdot3^a q^b$ above 30, for any prime $q>3$ and $a,b\ge1$. A [finite certificate](working-notes/lucas-frontier/sieve/audit_paired_27.py) covers the last congruence classes, including a possible returning prime. This is a computer-assisted draft for review.

![Aligning two periods in blocks of 27.](working-notes/lucas-frontier/sieve/paired-27.svg)

**Mixed exponents and returning primes.** Assume nonzero coprime $P,Q$ and $Q\equiv2\bmod4$. Two computer-assisted proof drafts cover the following indices for both signs of the discriminant.

* [Inverse slopes](working-notes/lucas-frontier/sieve/mixed-reflection.md) cover every $n>30$ divisible by four whose distinct odd prime factors have product at most 10,000. Exponents are unrestricted. [C++ certificate](working-notes/lucas-frontier/sieve/audit_mixed_reflection.cpp). [Lean proof of the floor identity](working-notes/lucas-frontier/sieve/MixedReflection.lean).
* [Returning primes](working-notes/lucas-frontier/sieve/return-support.md) covers $R^u q^v$ and its double, $R=5,7$, $q>R$ prime, $u,v\ge2$. [Python certificate](working-notes/lucas-frontier/sieve/audit_return_support.py).

![Two inverse slopes at 180.](working-notes/lucas-frontier/sieve/mixed-reflection.svg)

![A congruence forced by a returning prime.](working-notes/lucas-frontier/sieve/return-support.svg)

**Two ways to test mixed prime powers.** Take coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and odd primes $p<q$. These drafts cover the stated indices and their doubles.

* [Fourteen rational slopes](working-notes/lucas-frontier/sieve/return-grid.md) handle $p^a q$ with $p\ge5$, $a\ge2$, $q\equiv\pm1\bmod p^a$. Together with the [result at three](working-notes/lucas-frontier/sieve/paired-27.md) this covers every case in which the larger prime can return at this index shape. [C++ certificate](working-notes/lucas-frontier/sieve/return_grid.cpp).
* [Quarter turns](working-notes/lucas-frontier/sieve/quarter-turn.md) handle $p^a q^b$ for all $a,b\ge1$ if $q>65536$, $p^2\not\equiv-1\bmod q$ and a power of two is $-1$ modulo the odd part of $(q-1)/2$. This paper argument uses a symmetry of two intervals. [Illustrative check](working-notes/lucas-frontier/sieve/audit_quarter_turn.py).

![Three lines used to partition the possible cutoffs.](working-notes/lucas-frontier/sieve/return-grid.svg)

![Separating the four denominator steps by direction.](working-notes/lucas-frontier/sieve/quarter-turn.svg)

**All multiplicities with odd radical at most 10,000.** Under $Q\equiv2\bmod4$ and nonzero coprime $P,Q$, the [combined proof draft](working-notes/lucas-frontier/sieve/odd-radical.md) covers every $n>30$ whose distinct odd prime factors have product at most 10,000. The exponents, including that of two, can be arbitrarily large. [C++ verification](working-notes/lucas-frontier/sieve/audit_odd_radical.cpp) and [independent Python implementation](working-notes/lucas-frontier/sieve/check_odd_radical.py) check the finite part. The arithmetic reduction relies on the linked drafts.

![The end and midpoint comparisons at 45.](working-notes/lucas-frontier/sieve/odd-radical.svg)

**Bounding the inverse-slope symmetry.** A [polynomial argument and a Kloosterman sum](working-notes/lucas-frontier/sieve/reflection-bound.md) show that for any fixed number of distinct odd index primes, the reflection equations can hold at only finitely many odd radicals. A [second counting argument](working-notes/lucas-frontier/sieve/singleton-note.md) treats a large prime occurring once. These are steps in the proof. They assume the earlier cutoff conclusion and do not address returning primes. [Numerical checks](working-notes/lucas-frontier/sieve/audit_reflection_bound.py) and [counting examples](working-notes/lucas-frontier/sieve/check_singleton.py) illustrate the arguments.

![A shift by ten at index 315.](working-notes/lucas-frontier/sieve/reflection-bound.svg)

![Comparing residue classes in a single interval.](working-notes/lucas-frontier/sieve/singleton-note.svg)

**Arbitrary exponents with one large prime.** For nonzero coprime $P,Q$ with $Q\equiv2\bmod4$, write $N$ odd, $q$ its largest prime and $M$ the product of the other distinct primes. The [combined proof draft](working-notes/lucas-frontier/sieve/sign-extension.md) treats $N,2N$ above 30 when $q>M$ and a power of two is $-1$ modulo the odd part of $q-1$. When all odd primes repeat the size inequality is unnecessary. See the [prefix argument](working-notes/lucas-frontier/sieve/sign-fibers.md) and the alternative [returning-prime descent](working-notes/lucas-frontier/sieve/return-turn.md). The [algebra](working-notes/lucas-frontier/sieve/audit_sign_extension.py), [endpoints](working-notes/lucas-frontier/sieve/audit_sign_fibers.py) and [descent](working-notes/lucas-frontier/sieve/audit_return_turn.py) have illustrative checks. These drafts await independent mathematical review.

![The extra sign retained by a quadratic extension.](working-notes/lucas-frontier/sieve/sign-extension.svg)

![Two endpoints change the projected sign.](working-notes/lucas-frontier/sieve/sign-fibers.svg)

![Descent to a smaller pair of integers.](working-notes/lucas-frontier/sieve/return-turn.svg)

**A test using both signs.** The [oriented sign calculation](working-notes/lucas-frontier/sieve/oriented.md) gives a necessary overlap condition independent of the order of two. At 29 an artificial vector passes the projected tests while the actual list of signs reveals an obstruction. The [finite check](working-notes/lucas-frontier/sieve/audit_oriented.py) covers 1,660 pairs. [Lean](working-notes/lucas-frontier/sieve/CyclicSigns.lean) verifies the earlier cyclic projection implication under its stated power-of-two hypothesis. [Verification log](working-notes/lucas-frontier/sieve/cyclic-signs-lean.txt).

![Two lifts at 29 that become identical after projection.](working-notes/lucas-frontier/sieve/oriented.svg)

**Lucas sequences · Six indices and a uniform restriction on returns**

A witness first divides $U_n$ at that index, avoids the discriminant, and occurs to odd order. These are proof drafts for coprime nonzero integer coefficients with distinct roots and nontorsion root ratio. Ian Doxsee used Astra 6.3 extensively. The arithmetic proofs await independent review.

* The [index-28 argument](working-notes/lucas-frontier/sieve/twenty-eight.md) and [second rank calculation](working-notes/lucas-frontier/sieve/descent28.md) would cover $2^u7^v$ for every $u\ge2,v\ge1$ with either sign of the discriminant. This includes 56. [Lean](working-notes/lucas-frontier/sieve/SixIndices.lean) checks that assuming this and the five previous universal index claims leaves the [sampled squarefree problem and 22 extra tests](working-notes/lucas-frontier/sieve/sample-coverage.md#update-with-a-sixth-proposed-universal-index).

![Eleven possibilities on the genus-two curve shrink to the three centers](working-notes/lucas-frontier/sieve/twenty-eight.svg)

* For complex roots suppose $q$ first appears at $H$ whose odd part is at least five, with $q$ outside the discriminant. [Splitting a period](working-notes/lucas-frontier/sieve/split-period.md) shows that a failure at any $Hq^b$, $b\ge1$, would require the codimension of the sine signature space to grow at least on the scale of $(\log q)^{1/7}$. For bounded deficiency this gives an eventual result uniform in the first index and the coefficients.

![The shift between shorter periods cannot align with the grid](working-notes/lucas-frontier/sieve/split-period.svg)

* [Comparing the first changes](working-notes/lucas-frontier/sieve/short-jump.md) allows even sets of signature positions. At $q=8831$ no triple works, yet the pair $2,3$ suffices for a return from $H=69$.

![The faster copy reaches its first change ahead of the other copy](working-notes/lucas-frontier/sieve/short-jump.svg)

* [FullReturn.lean](working-notes/lucas-frontier/sieve/FullReturn.lean) checks how the [full-rank argument](working-notes/lucas-frontier/sieve/period-switch.md#what-lean-now-covers) works given the order, rank and arithmetic inputs. The projection by Hilbert reciprocity remains to be formalized.

![Arithmetic inputs to the Lean proof](working-notes/lucas-frontier/sieve/full-return.svg)

**Lucas sequences · When the angle drops out**

For the recurrence $U_{i+2}=PU_{i+1}-QU_i$, a witness is a prime outside the discriminant that first appears at the specified index to odd order. The following are research drafts for coprime nonzero integer coefficients with complex roots and nontorsion root ratio. Ian Doxsee used Astra 6.3 extensively. Independent mathematical review is pending.

* Suppose an odd prime $q$ outside the discriminant first appears at $H$ with odd part at least five. The [period argument](working-notes/lucas-frontier/sieve/period-switch.md) gives witnesses at **all $Hq^b$, $b\ge1$**, if the sine units at $q$ have full signature rank. There are also tests with missing signatures. For $q=46489$ this removes the old angle restriction completely. The [Lean parity proof](working-notes/lucas-frontier/sieve/PeriodSwitch.lean) and [conditional multiplier proof](working-notes/lucas-frontier/sieve/TwoMultipliers.lean) cover finite steps. Reciprocity remains a paper argument.

![Twenty signs for the return from 5 to 205](working-notes/lucas-frontier/sieve/period-switch.svg)

* The [short signature test](working-notes/lucas-frontier/sieve/period-switch.md#4-three-positions-can-replace-full-rank) also works at some primes with missing signatures. At $q=14281$ a single indicator supported on $1,2,6$ suffices for every return from $H=357$.

![Three binary remainders add to zero](working-notes/lucas-frontier/sieve/short-signatures.svg)

* [Translated intervals](working-notes/lucas-frontier/sieve/offset-grid.md) remove the angular radius for sufficiently large retained conductors under a simultaneous congruence, including cases without an old prime. The normalization and nonconstant word requirements matter.

![Two translated intervals have four surviving endpoints](working-notes/lucas-frontier/sieve/offset-grid.svg)

* Without a signature test, [successive samples](working-notes/lucas-frontier/sieve/digit-spacing.md) constrain the leading digits of a hypothetical failure to one common set. The bound concerns continuous angles. It does not exclude an individual sequence.

![An isolated exponent can cancel against a given partner at just one start in this example](working-notes/lucas-frontier/sieve/digit-spacing.svg)

* The [smooth-number argument](working-notes/lucas-frontier/sieve/smooth-twist.md) removes the exceptional set of primes for a narrower coefficient range. At fixed $H$ the exponent threshold for the small ratio drops from $1/4$ to $1/(4\sqrt e)$.

![How two residues are compared in one progression](working-notes/lucas-frontier/sieve/smooth-twist.svg)

**Lucas sequences · A small exceptional set for varying coefficients**

Suppose $q$ first divides a nondegenerate coprime Lucas sequence at $H$, outside the discriminant. The [multiplier sieve](working-notes/lucas-frontier/sieve/multiplier-sieve.md) combines the angular test below with Heath-Brown’s quadratic large sieve. Take nonreal roots, odd part of $H$ at least five, $H\le B=o(\log X/\log\log X)$ and $|P|\le q^{(1-\eta)/\varphi(H)}$ for fixed $0<\eta<1$. Apart from at most $X^{o(1)}$ primes $q$ between $X$ and $2X$, **every** such sequence has a witness at every $Hq^b$, $b\ge1$. The exceptional set is shared across the allowed coefficients. This is a proof draft about varying sequences and gives no eventual bound for a fixed sequence. Ian Doxsee used Astra 6.3 extensively.

![Four equal characters force all six pair products to be squares](working-notes/lucas-frontier/sieve/multiplier-sieve.svg)

**Lucas sequences · Keeping prime powers and testing returning primes**

For coprime nonzero $P,Q$ with nontorsion root ratio, take $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ arriving for the first time with odd valuation. These are proof drafts for independent review. Ian Doxsee used Astra 6.3 extensively.

* **Two integers settle infinitely many indices.** For $P=1$ and positive $Q$ in [six explicit classes](working-notes/lucas-frontier/sieve/two-multipliers.md), the prime 46489 first appears at 13. Comparing $-12$ and $-38$ then gives a witness at every $13\cdot46489^b$, $b\ge1$. This illustrates a criterion valid for arbitrary coefficient parities.

![Two multipliers with opposite characters give identical interval counts](working-notes/lucas-frontier/sieve/two-multipliers.svg)

* **What small-prime tests can see.** [Shorter neighbor moduli](working-notes/lucas-frontier/sieve/neighbor-compression.md) use repeated factors before testing a candidate old prime. They extend four tests across coefficient parities and both root types, and give three extra tests when the first index is a multiple of 72. For each fixed first index with an odd prime factor, a positive proportion of candidate primes still survive even the extended tests. [Fourteen Lean declarations](working-notes/lucas-frontier/sieve/auxiliary-lean.txt) check [local implications](working-notes/lucas-frontier/sieve/neighbor-compression.md#what-lean-checks).

![Reducing the two neighbor moduli for 19 and 31](working-notes/lucas-frontier/sieve/neighbor-compression.svg)

* **Change the angle by retaining powers.** For nonreal roots [the five-interval proof](working-notes/lucas-frontier/sieve/power-centers.md) allows odd conductors $D=Mq^b$ containing every odd prime of the index. It requires $M\ge5$ and $4\mid Q^t$ for even $Q$ at the chosen stride $t$. With a bounded number of primes and sufficiently large $D$, the exponent in the interval radius rises from $3/4$ to $5/6$ for $b\ge2$ and $7/8$ for $b\ge3$. Exact matches of the two interval words require separate treatment unless a return is known. There is also a finite test for known returns without a support bound.

![Four comparisons cancel the effects of the extra boundary](working-notes/lucas-frontier/sieve/power-centers.svg)

* **Why more centers are difficult.** [An obstruction for short unit signatures](working-notes/lucas-frontier/sieve/farey-obstruction.md) quantifies why one cannot simply isolate an arbitrary rational threshold by the previous method. This leaves open comparisons using several boundaries together.

![A signature that jumps at one fifth also jumps at two fifths](working-notes/lucas-frontier/sieve/farey-obstruction.svg)

**Lucas sequences · Five intervals and a direct residue test**

Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness first divides the sequence at the index in question, avoids the discriminant and occurs to odd order. Write $m=Mq$ for the product of the distinct odd primes in the index, with $q$ the largest. These are proof drafts for review, developed with extensive use of Astra 6.3.

* **No cutoff calculation.** When at least two odd primes occur and each occurs at least twice, [four small primes](working-notes/lucas-frontier/sieve/return-filter.md) give a witness unless $q$ lies in 60 of 1920 reduced classes modulo 9240. This counts classes only. Both real and nonreal roots are allowed.

![How four successive residue tests leave 60 classes](working-notes/lucas-frontier/sieve/return-filter.svg)

* **Allow individual primes to occur once.** For nonreal roots take $M\ge5$, exclude the indices $m,2m,4m$, and bound the number of distinct primes. For sufficiently large $m$ a witness exists if the [folded cutoff](working-notes/lucas-frontier/sieve/separated-signs.md#2-a-short-sum-of-interval-indicators) lies within $10^{-6}m^{3/4}$ of any of $0,m/6,m/4,m/3,m/2$. Outside the same 60 classes the radius grows to $m^{1-\varepsilon}$ for each fixed $0<\varepsilon<1$. See [the fraction argument and combined statement](working-notes/lucas-frontier/sieve/opposite-fraction.md) and [the three interior comparisons](working-notes/lucas-frontier/sieve/shifted-centers.md). Arbitrary positive exponents are allowed subject to the exclusions. The gaps still leave most cutoffs untreated asymptotically.

![Opposite parity for two multipliers in one class](working-notes/lucas-frontier/sieve/opposite-fraction.svg)

![How a shift changes the number of hits near one third](working-notes/lucas-frontier/sieve/shifted-centers.svg)

* [A limit on the earlier lifting strategy](working-notes/lucas-frontier/sieve/barrier.md) explains why cancelling one position at a time can still require very large multipliers. [Eight checked Lean lemmas](working-notes/lucas-frontier/sieve/opposite-fraction-lean.txt) cover the new fraction and its size obstruction. The distribution estimates and Lucas deductions remain paper arguments.

![Three rows reproduce division by every small odd part](working-notes/lucas-frontier/sieve/barrier.svg)

**Lucas sequences · A larger gap at the half endpoint**

The first three results constrain a possible missing witness in the [returning-prime case](working-notes/lucas-frontier/sieve/inertia-overlap.md). Take nonreal roots, $Q\equiv2\bmod4$, odd radical $m=Mq$ with largest prime $q$ and $M\ge5$, and an index outside $m,2m,4m$. The old prime $q$ occurs to odd order in the cyclotomic factor. The distance of the folded cutoff $K$ from the last position is $(X+1)/2$ where $X=m-2K-2$. These are **proof drafts for review**. Ian Doxsee used Astra 6.3 extensively.

* [A prime beyond the list](working-notes/lucas-frontier/sieve/rough-lift.md) replaces a long search through powers of two. For $m=pq$ the bound on $X$ improves from the square-root scale for comparable primes to $X>m^{2/3-\eta}$ for every fixed $\eta>0$ and sufficiently large $m$, with no relative size restriction on the primes. Combined with the earlier even-valuation result, this gives a witness near either endpoint without testing the old valuation. For more primes the new bound depends on the smallest one. The interior remains open.

![Why the odd list through nine admits a multiplier of thirty-four](working-notes/lucas-frontier/sieve/rough-lift.svg)

* [Consecutive comparisons](working-notes/lucas-frontier/sieve/adjacent-counts.md) push the second cutoff away from both ends even when small prime factors stay fixed. In the exponent $-C/\log\log M$ the old $C=10$ becomes any $C>\log 2$. This assumes boundedly many distinct primes and $X\le m^{1-\varepsilon}$. The same note shows why choosing a fixed menu of comparisons from the denominator alone can fail.

![Matching neighboring common factors at modulus 435](working-notes/lucas-frontier/sieve/adjacent-counts.svg)

* [At both quarters](working-notes/lucas-frontier/sieve/projected-quarters.md) we can now allow every fixed prime at once under the same size and support hypotheses. The proof tracks the shifts contributed by their divisors.

![Removing the fixed factors three and five together](working-notes/lucas-frontier/sieve/projected-quarters.svg)

* [A different case with both coefficients odd](working-notes/lucas-frontier/sieve/even-collision.md) gives witnesses at $N=p^a q^b$ and $2N$ under the linked size, inversion and digit conditions. When inversion holds modulo the whole odd part, the extra exclusion for a square root of minus one is gone. The direction of a crossing recovers information lost by adding the two positions.

![Multiplication by 17 interchanges the magnitudes eight and nine modulo 29](working-notes/lucas-frontier/sieve/even-collision.svg)

[Run the ten Lean checks](working-notes/lucas-frontier/sieve/verify_rough_lift.sh) or [inspect their axiom report](working-notes/lucas-frontier/sieve/rough-lift-lean.txt). They verify selected steps. The full analytic and arithmetic arguments still require review.

**Lean verification of the two-thirds argument.** The [proof guide](working-notes/lucas-frontier/sieve/lift-theorem.md) separates the finite fold from the asymptotic estimates. Lean checks every step of the shared-prime descent and proves [periodicity of the strict count](working-notes/lucas-frontier/sieve/LiftTheorem.lean) under a finite comparison law and size conditions. The [endpoint deduction](working-notes/lucas-frontier/sieve/EndpointGap.lean) uses the project's actual Lucas witness definition and five explicit paper inputs. [Reproduce the checks](working-notes/lucas-frontier/sieve/verify_lift_theorem.sh) or [read the axiom report](working-notes/lucas-frontier/sieve/lift-theorem-lean.txt).

![Folding a pair whose entries share the prime seventeen](working-notes/lucas-frontier/sieve/lift-theorem.svg)

**Lucas sequences · Denominators that grow with the index**

These four proof drafts concern complex roots. Ian Doxsee used Astra 6.3 extensively. [Fourteen Lean checks](working-notes/lucas-frontier/sieve/moving-lifts-lean.txt) cover selected steps. Use the [runner](working-notes/lucas-frontier/sieve/verify_moving_lifts.sh) to reproduce them. The full arguments still need independent review.

* [Moving rational cutoffs](working-notes/lucas-frontier/sieve/moving-lifts.md). In the returning-prime case with the stated growth conditions, the near-half exclusion now holds simultaneously through denominator $c\log_2\log m$ for each fixed $0<c<2$ and for certain families up to $m^\delta$. Multiplying a denominator by two leaves the bound on possible boundary visits unchanged. Other growing odd parts remain open.

![The allowed starting slopes leave only one candidate step for denominator 28](working-notes/lucas-frontier/sieve/moving-lifts.svg)

* [Keeping the direction of each crossing](working-notes/lucas-frontier/sieve/directed-lists.md) replaces an arbitrary fixed exponent loss at both lower endpoints by $10/\log\log M$ for sufficiently large $M$ with the specified prime factors. [Combining both arguments](working-notes/lucas-frontier/sieve/moving-lifts.md#6-combining-the-two-restrictions) restricts the numerator and denominator of any surviving approximation.

![Only the point at 13 crosses the first multiple](working-notes/lucas-frontier/sieve/directed-lists.svg)

* [Projection past a small prime](working-notes/lucas-frontier/sieve/projected-thirds.md) removes the growth condition on individual prime factors for the two centers $1/3,2/3$, including when three divides the radical. A bound on the number of prime factors remains.

![Two lifts recover the effect of a missing multiplier](working-notes/lucas-frontier/sieve/projected-thirds.svg)

* [Excluding the other reference](working-notes/lucas-frontier/sieve/wrong-anchors.md) for odd coefficients and two nonreturning primes rules out three misplaced cutoffs without inversion. The separate witness criterion retains inversion at one prime and reduces the separation exclusions from at most $10l$ to at most $2l$ residues under a larger size bound.

![One extra hit at a displaced sixth](working-notes/lucas-frontier/sieve/wrong-anchors.svg)

**Lucas sequences · What changed at the endpoints**

These four proof drafts concern complex roots. Ian Doxsee used Astra 6.3 extensively. [Six Lean results](working-notes/lucas-frontier/sieve/folded-lifts-lean.txt) check local steps. The analytic estimates and arithmetic reductions still need independent review.

* [Rational cutoffs](working-notes/lucas-frontier/sieve/rational-lifts.md). For two odd index primes in the returning case with $Q\equiv2\bmod4$, the near-half exclusion expands from the single interior center $1/2$ to **every fixed rational** in the normalized lower coordinate. The threshold depends on the rational.

![Two lifted counts and a constant recover the first sixth](working-notes/lucas-frontier/sieve/rational-lifts.svg)

* [Composite moduli](working-notes/lucas-frontier/sieve/filtered-descent.md). With odd radical $m=Mq$ and $q$ the largest prime, the rational approximation and exclusion arguments extend from prime $M$ to composite $M$ whose prime factors are all at least $m^\kappa$ for fixed $\kappa>0$. Fixed small prime factors and growing denominators remain open.

![Odd multipliers with a common divisor repeat the same distance](working-notes/lucas-frontier/sieve/filtered-descent.svg)

* [Three inversions](working-notes/lucas-frontier/sieve/three-inversions.md). When both the directed interval and its complement have at least two positions, the lower bound on the smaller margin improves from $p^{1/6-\varepsilon}$ to $p^{1-\varepsilon}$ for sufficiently large $p$.

![Three inversion pairs isolate two boundary crossings](working-notes/lucas-frontier/sieve/three-inversions.svg)

* [Twin primes](working-notes/lucas-frontier/sieve/twin-anchor.md). The earlier separation test excluded every twin pair. For odd coefficients, a modular inversion and size condition at **either** prime now suffice for witnesses at $pq,2pq$ when $pq>4\pi Q$ and the twins are sufficiently large. Repeated factors require an additional test.

![Two exceptional positions at the other prime reveal the wrong cutoff](working-notes/lucas-frontier/sieve/twin-anchor.svg)

**Lucas sequences near the half endpoint.** Four research drafts, prepared with extensive use of Astra 6.3, exploit symmetries of interval counts. [Five Lean results](working-notes/lucas-frontier/sieve/odd-descent-lean.txt) cover selected steps. The arithmetic and asymptotic proofs still need review.

* [A complementary triangle](working-notes/lucas-frontier/sieve/odd-triangle.md) rules out a cutoff near one half together with a smaller cutoff near one quarter in the stated returning-prime regime.

![The paired distances straddle the midpoint at all three vertices](working-notes/lucas-frontier/sieve/odd-triangle.svg)

* [A Euclidean algorithm for overlaps](working-notes/lucas-frontier/sieve/odd-descent.md) forces any remaining failure near one half with two odd index primes into small neighborhoods of rationals with odd numerator.

![Swap the entries and fold by twice the denominator until one entry is zero](working-notes/lucas-frontier/sieve/odd-descent.svg)

* [Projection at one index prime](working-notes/lucas-frontier/sieve/smaller-anchor.md) avoids signature calculations for qualifying odd-coefficient sequences. A modular condition at the chosen prime, separation and size restrictions remain. The argument extends to growing numbers of primes under extra hypotheses.

![Locating a block and then determining the exact cutoff](working-notes/lucas-frontier/sieve/smaller-anchor.svg)

* [An inversion symmetry](working-notes/lucas-frontier/sieve/directed-inverse.md) constrains both ends of an interval of directed ratios. In particular it excludes a zero margin whenever the interval and its complement both have at least two positions.

![Two multipliers linked by inversion give different count parities](working-notes/lucas-frontier/sieve/directed-inverse.svg)

**Lucas sequences with two index primes and beyond.** These proof drafts, developed with extensive use of Astra 6.3, seek a prime outside the discriminant that divides a term to odd valuation at its first appearance. [Seven Lean checks](working-notes/lucas-frontier/sieve/directed-gap-lean.txt) verify specific implications. The full proofs remain open to review.

* [Three overlaps](working-notes/lucas-frontier/sieve/cross-gaps.md) cancel the smaller-modulus terms at a returning prime. The resulting lower bound for the cutoff allows arbitrarily many index primes. The bound is stronger when their number is bounded.

![Two equal counts cancel and force the third count to be even](working-notes/lucas-frontier/sieve/cross-gaps.svg)

* [Directed ratios](working-notes/lucas-frontier/sieve/directed-gap.md) preserve the orientation of the two smaller endpoints. For two index primes their separation must be at most one or large in terms of the smaller prime.

![An interval with one directed hit under multiplication by 27 modulo 43](working-notes/lucas-frontier/sieve/directed-gap.svg)

* [A single copy of the larger prime](working-notes/lucas-frontier/sieve/short-anchor.md) extends the odd-coefficient proof to products of two distinct primes under the stated hypotheses. Repeating only the smaller prime needs an additional condition.

![Seven products land in the reference progression](working-notes/lucas-frontier/sieve/short-anchor.svg)

* [Rotating the reference intervals](working-notes/lucas-frontier/sieve/anchor-rotations.md) replaces the larger-prime signature test in some cases with modular arithmetic on a smaller divisor. One nonidentity symmetry also suffices for sufficiently large primes under the stated exclusions.

![Two possible first exponents for each of the two reference intervals](working-notes/lucas-frontier/sieve/anchor-rotations.svg)

**Lucas sequences and repeated primes.** Four proof drafts for review, developed with extensive use of Astra 6.3. A witness is a prime outside the discriminant dividing the term to odd valuation at its first appearance. [Eight Lean checks](working-notes/lucas-frontier/sieve/overlap-descent-lean.txt) cover selected steps. The arithmetic arguments still require review.

* [Measuring both exponents at the larger prime](working-notes/lucas-frontier/sieve/larger-digit.md) treats odd coefficients with complex roots, subject to the stated tests and size conditions. It handles every positive exponent at the smaller prime once the larger one occurs at least twice.

![A bound at the larger prime selects one of the candidate lifts](working-notes/lucas-frontier/sieve/larger-digit.svg)

* [Recovering every overlap](working-notes/lucas-frontier/sieve/lower-overlap.md) determines the full parity table from two shorter prefixes and a character when the largest prime returns to odd order.

![Counting each directed edge at its larger endpoint](working-notes/lucas-frontier/sieve/lower-overlap.svg)

* [Five excluded neighborhoods](working-notes/lucas-frontier/sieve/character-gaps.md) uses that character to rule out cutoffs near zero, one sixth, one quarter, one third and one half. The bound is uniform in the number of index primes in this returning case.

![Two multipliers with different characters send the three added positions inside the prefix](working-notes/lucas-frontier/sieve/character-gaps.svg)

* [Two additive differences](working-notes/lucas-frontier/sieve/two-differences.md) weakens the required symmetry bound for a growing number of index primes when the product of the other primes is comparable to the largest. A substantial symmetry assumption remains.

![Two orders of taking differences give the same array](working-notes/lucas-frontier/sieve/two-differences.svg)

**Lucas sequences with unbounded exponents.** These are proof drafts for review, prepared with extensive use of Astra 6.3. Take nonzero coprime coefficients in $U_{j+2}=PU_{j+1}-QU_j$, starting at $0,1$. A witness is a prime outside $P^2-4Q$ first dividing the sequence to odd order at the indicated index, with no earlier occurrence.

For $Q\equiv2\bmod4$, the [determinant argument](working-notes/lucas-frontier/sieve/rotation-determinant.md) gives a witness at every $2^c N$, $c\ge0$, with odd radical $\operatorname{rad}N=Mq$, $M>1$ and $q$ prime, when $(q-1)/t_q\ge 2r$ and $q>\max(200rM,(3M)^{r/(r-1)})$ for some integer $r\ge2$. The period $t_q$ is computed at $q$ alone. There is no cap on the number of primes in $M$. A [large minor](working-notes/lucas-frontier/sieve/rotation-determinant.md#a-stronger-bound-from-a-large-minor) gives a further tradeoff.

![A rotated sequence of changes must fit in two short windows.](working-notes/lucas-frontier/sieve/rotation-determinant.svg)

A [new overlap law](working-notes/lucas-frontier/sieve/inertia-overlap.md) keeps track of a returning prime even without a signature test. It excludes ranges of possible cutoffs with arbitrarily many prime factors. [Lean](working-notes/lucas-frontier/sieve/InertiaOverlap.lean) checks two counting steps. For $n=8Mq$ with $M$ odd squarefree, [two further slopes](working-notes/lucas-frontier/sieve/half-slopes.md) exclude more than half the possible remainders in the returning case when $3\nmid M$.

![Multipliers agreeing modulo five would need the same parity.](working-notes/lucas-frontier/sieve/inertia-overlap.svg)

![The first interval excluded by two slopes, before reflection.](working-notes/lucas-frontier/sieve/half-slopes.svg)

For **odd coefficients and complex roots** of nontorsion ratio, the [digit argument](working-notes/lucas-frontier/sieve/anchor-digits.md) gives tests independent of exponent in the stated range. For example, the drafts give a witness at every $2^c29^a199^b>24\pi Q$ with $c\ge0$ and $a,b\ge1$.

![Two roundings determine how the next digit lifts.](working-notes/lucas-frontier/sieve/anchor-digits.svg)

**Sampling at stride four.** These are proof drafts for independent review, developed with extensive use of Astra 6.3. Suppose $P,Q$ are coprime nonzero integers with $Q\equiv2\bmod4$. A witness first divides $U_n$ at this index, avoids $P^2-4Q$ and occurs to odd order. Both real and complex roots are allowed.

At $n=8m$, with $m=Mq$ odd squarefree and composite and $q$ its largest prime, the [two floors](working-notes/lucas-frontier/sieve/aligned-slopes.md) and [level 24 argument](working-notes/lucas-frontier/sieve/twenty-four.md) exclude both signs of a square. A [returning prime](working-notes/lucas-frontier/sieve/returning-eight.md) could still obstruct a witness only if $q\equiv\pm1\bmod\operatorname{lcm}(16M,3)$. There is no limit on the number of primes in this test.

![At index 280 the upper and lower counts agree term by term.](working-notes/lucas-frontier/sieve/aligned-slopes.svg)

![The two cutoff regions at a multiple of 24.](working-notes/lucas-frontier/sieve/twenty-four.svg)

![Real signs control a cubic in the returning-prime argument.](working-notes/lucas-frontier/sieve/returning-eight.svg)

The [finite reduction](working-notes/lucas-frontier/sieve/returning-blocks.md) gives a witness for **all** larger primes $q$ if $1<M\le88$. In particular the drafts cover every $30<8m\le10^6$ for odd squarefree $m$. The reduction itself works at arbitrary fixed cofactors. Only the [floor comparison](working-notes/lucas-frontier/sieve/AlignedSlopes.lean), [level 24 identities](working-notes/lucas-frontier/sieve/Level24.lean) and [block identities](working-notes/lucas-frontier/sieve/BlockSlope.lean) have been checked in Lean here.

![A whole period can be dropped without changing the test.](working-notes/lucas-frontier/sieve/returning-blocks.svg)

**Other strides and prime counts.** At $9M,18M$ with $M>1$ squarefree and prime to six, [divisor counts](working-notes/lucas-frontier/sieve/nines.md) give a witness when some prime in $M$ is $\pm1\bmod9$ and its largest prime $q$ is outside $\pm1\bmod(9M/q)$. For arbitrary exponents on any odd radical $Mq$, the [rotation argument](working-notes/lucas-frontier/sieve/rotating-mask.md) suffices when $q>12M^2$, $M>1$ and $(q-1)/t_q\ge4$ for the signature period defined there.

![Pairing divisors modulo nine.](working-notes/lucas-frontier/sieve/nines.svg)

![A period of the coprimality pattern detects a forbidden rotation.](working-notes/lucas-frontier/sieve/rotating-mask.svg)

**Both coefficients odd and roots complex.** The [two-prime argument](working-notes/lucas-frontier/sieve/anchored-powers.md) gives a witness for example at every $n=2^c19^a163^b>24\pi Q$ with $c\ge0$ and $a,b\ge1$, assuming a nontorsion root ratio. Other prime pairs require the stated size, congruence and sign hypotheses.

![Intervals beginning or ending at a third give different sets after multiplication.](working-notes/lucas-frontier/sieve/anchored-powers.svg)

**A two-prime criterion with six residue classes left.** For $Q\equiv2\bmod4$ and each of the 7,760 primes $20000<p\le104976$, the [combined draft](working-notes/lucas-frontier/sieve/two-prime-map.md#six-residue-classes-left-by-the-combined-test) gives a first prime divisor outside the discriminant to odd valuation at every $2^c p^a q^b$ with $a,b\ge1$, $c\ge0$, for larger primes $q$ outside $\pm1$ modulo **both** $8p$ and $12p$. Exactly six invertible classes modulo $24p$ lie outside this criterion. The proof uses [three crossings](working-notes/lucas-frontier/sieve/aligned-neighbors.md) and [four and eight crossings](working-notes/lucas-frontier/sieve/quarter-neighbors.md). A [finite residue calculation](working-notes/lucas-frontier/sieve/quarter-sieve.md) handles six offsets near the quarter point. The larger prime has no upper bound.

![A three-step sum becomes a middle-third count.](working-notes/lucas-frontier/sieve/aligned-neighbors.svg)

![Pairing odd positions at eight crossings.](working-notes/lucas-frontier/sieve/quarter-neighbors.svg)

Both proofs use [a common boundary argument](working-notes/lucas-frontier/sieve/boundary-rotation.md). Lean checks the [two reflections](working-notes/lucas-frontier/sieve/TwoCenters.lean) used to separate the sign corrections.

![A largest point survives cancellation.](working-notes/lucas-frontier/sieve/boundary-rotation.svg)

**When no signature bound is available.** The [endpoint grids](working-notes/lucas-frontier/sieve/one-step.md) restrict the location of a hypothetical failure. The [divisor test](working-notes/lucas-frontier/sieve/divisors.md) also settles the smaller-prime projection exception at 29. Lean checks its [final order argument](working-notes/lucas-frontier/sieve/JumpExtreme.lean).

![Endpoint grids on the circle.](working-notes/lucas-frontier/sieve/one-step.svg)

![A jump with no partner.](working-notes/lucas-frontier/sieve/divisors.svg)

**Other complex-root sequences.** For even $P$ or $4\mid Q$, a [separate proof draft](working-notes/lucas-frontier/sieve/zero-lifts.md) lifts the cutoff through repeated factors under explicit signature and size conditions. No signature test at $q$ is required when it occurs just once. None of these drafts has end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively.

![One crossing rules out the wrong lift.](working-notes/lucas-frontier/sieve/zero-lifts.svg)

**An explicit lower threshold and no upper comparison.** For $Q\equiv2\bmod4$, $20000\le p<q$ prime and $q\not\equiv\pm1\bmod p$, the [common remainder draft](working-notes/lucas-frontier/sieve/unbounded.md) treats every $2^c p^a q^b$ with $c\ge0$ and $a,b\ge1$. Only $p$ needs a [sign test](working-notes/lucas-frontier/sieve/two-prime-map.md), waived for the 7,760 primes in $20000\le p\le104976$. Two Lean files check parts of the proof. The argument uses the fact that two small remainders must agree if their difference is divisible by a sufficiently large common factor.

![A chain of four denominators with large shared factors](working-notes/lucas-frontier/sieve/unbounded.svg)

**More than two index primes.** The [growing-support draft](working-notes/lucas-frontier/sieve/growing-overlap.md) uses a single tested prime, which can be smaller than the largest. It allows some coincidences between divisor residues. The hypotheses still require a sufficiently large radical, a bound on the number of distinct primes, and the stated residue and sign conditions.

![Two divisor residues coincide, but the final denominator still constrains the cutoff](working-notes/lucas-frontier/sieve/growing-overlap.svg)

**Allowing the comparison exponent to grow.** In the [two-prime problem](working-notes/lucas-frontier/sieve/two-prime-map.md) the earlier asymptotic bound allowed $q\le p^C$ for each fixed $C$. The [new proof draft](working-notes/lucas-frontier/sieve/smooth.md) allows $C=10^{-4}\log\log p$ for all sufficiently large $p$, still assuming the smaller-prime test, $q\not\equiv\pm1\bmod p$ and $Q\equiv2\bmod4$. The gain is asymptotic. The threshold is far beyond practical examples.

![Lines with a common starting edge and two different ending edges](working-notes/lucas-frontier/sieve/smooth.svg)

When the two steps coincide at $p$, [short orbit sums](working-notes/lucas-frontier/sieve/short-orbit.md) give another sufficient condition for $q=2p\pm1$ and $q=4p\pm1$. A surviving segment would have to realize every ratio an even number of times. Lean checks two steps of the contradiction.

![A segment whose two extreme ratios have odd multiplicity](working-notes/lucas-frontier/sieve/short-orbit.svg)

**Larger ranges for two index primes.** For $Q\equiv2\bmod4$, the [updated table](working-notes/lucas-frontier/sieve/two-prime-map.md) includes an explicit range needing no sign test at either prime. The [six-symmetry argument and all-directions check](working-notes/lucas-frontier/sieve/six-symmetries.md) explain the improvement. The example at 29 shows why four symmetries alone can mislead.

![A sign pattern at 29 that survives the sine tests](working-notes/lucas-frontier/sieve/six-symmetries.svg)

The [neighbours of four times a prime](working-notes/lucas-frontier/sieve/fourfold.md) cover $q=4p\pm1$ under the smaller-prime condition. A finite residue calculation reduces all sizes to two cases.

![Two clusters survive the first 27 tests](working-notes/lucas-frontier/sieve/fourfold.svg)

A [complete strip of lattice points](working-notes/lucas-frontier/sieve/full-strip.md) detects intervals that would have too many or too few hits in one residue class. This narrows the possible lengths for arbitrarily large $q$.

![One extra solution makes a count odd](working-notes/lucas-frontier/sieve/full-strip.svg)

**Other odd prime factors allowed.** The [third and sixth argument](working-notes/lucas-frontier/sieve/third-cutoff.md) excludes two more regions of possible cutoffs, including for moduli divisible by three. The number of distinct primes is bounded and the old valuation must be even. Lean checks the exact split and sign obstruction. These results are proof drafts.

![Doubling splits the upper sixth into two regions](working-notes/lucas-frontier/sieve/third-cutoff.svg)

**A test at either index prime.** The [comparison table and proofs](working-notes/lucas-frontier/sieve/two-prime-map.md) concern $Q\equiv2\bmod4$ and $n=2^c p^a q^b$, $5\le p<q$, $a,b\ge1$, $c\ge0$. With the sign test at $p$, the [two neighbours](working-notes/lucas-frontier/sieve/twice-neighbors.md) finish every $q<3p$. For $q\not\equiv\pm1\bmod p$, the [single-line count](working-notes/lucas-frontier/sieve/single-block.md) and [two-slope argument](working-notes/lucas-frontier/sieve/clipped.md) work whenever $q<p^2$ or $150(\lfloor q/p^2\rfloor+1)<p$. All these are proof drafts for review.

![The two intervals at a neighbour of twice a prime.](working-notes/lucas-frontier/sieve/twice-neighbors.svg)

![Five hits on one line.](working-notes/lucas-frontier/sieve/single-block.svg)

![A second slope exposes an odd count.](working-notes/lucas-frontier/sieve/clipped.svg)

**Any fixed power of the smaller prime.** Under the same smaller-prime test and residue exclusion, [counting with reciprocal phases](working-notes/lucas-frontier/sieve/power-gap.md) allows $q\le p^C$ for any fixed $C>1$ once $p$ is sufficiently large depending on $C$. The [quarter cutoff](working-notes/lucas-frontier/sieve/rational-centers.md) uses the counting argument with more than two primes, assuming even valuation at the possible returning prime. The table lists precisely which parts Lean checks.

![Two small multipliers with different overlap parity.](working-notes/lucas-frontier/sieve/power-gap.svg)

![An interval at one quarter becomes a short progression.](working-notes/lucas-frontier/sieve/rational-centers.svg)

**Comparable primes without a sign test at the larger prime.** For $Q\equiv2\bmod4$ and primes $5\le p<q<3p$ with $q\ne2p\pm1$, the [single-overlap proof draft](working-notes/lucas-frontier/sieve/comparable.md) needs a sign test at $p$ alone. It allows all positive exponents on both primes and any power of two. The last step counts one overlap where reciprocity would require even parity.

![One of two candidates survives at 11 and 29.](working-notes/lucas-frontier/sieve/comparable.svg)

**Sampling when the largest prime need not dominate.** For $Q\equiv2\bmod4$ the [uniform proof draft](working-notes/lucas-frontier/sieve/separated-signs.md) handles both root types and every exponent pattern on sufficiently large odd radicals with a fixed number of primes, under a shared power-of-two congruence after removing bounded factors. The [interval proof](working-notes/lucas-frontier/sieve/separated-grid.md) moves just the largest prime coordinate. [Lean](working-notes/lucas-frontier/sieve/GridParity.lean) checks simultaneous approximation and the last counting step. The example uses three primes of 71, 153 and 188 digits.

![Choosing a residue to prevent cancellation at the other boundary.](working-notes/lucas-frontier/sieve/separated-grid.svg)

**Two unbounded index primes.** Two additional arguments handle specific families above the finite cutoff. The [row comparison](working-notes/lucas-frontier/sieve/vandermonde-rows.md) keeps the smaller prime coordinate to detect a change that could disappear on summing all rows. The [order-three calculation](working-notes/lucas-frontier/sieve/cubic-collision.md) resolves certain collisions between the two interval steps. Each has explicit modular hypotheses.

![Two frequencies on a block of consecutive rows.](working-notes/lucas-frontier/sieve/vandermonde-rows.svg)

![The interval lengths left by an order-three rotation.](working-notes/lucas-frontier/sieve/cubic-collision.svg)

**Which index primes can be retained together?** The [fixed-conductor test](working-notes/lucas-frontier/sieve/prescribed-support.md) loses fewer classes at modulus 49. Its [extension to odd prime powers](working-notes/lucas-frontier/sieve/faithful-lift.md) loses just four unit classes at $61^2$ before a separate check for old factors. These results vary one recurrence coefficient and give a prime set depending on the sequence. [Lean](working-notes/lucas-frontier/sieve/CharacterTransfer.lean) verifies the finite differences of one character.

![Newly admitted classes at modulus 49.](working-notes/lucas-frontier/sieve/prescribed-support.svg)

![Comparing the first filter at modulus 3721.](working-notes/lucas-frontier/sieve/faithful-lift.svg)

**Which squarefree result would finish the proof?** The [eight-support reduction](working-notes/lucas-frontier/sieve/sample-coverage.md) in Lean shows why, for $Q\equiv2\bmod4$, the earlier small-radical draft covers all 28 additional tests under sampling. For arbitrary admissible coefficients, the five universal drafts would leave 23 such tests alongside squarefree indices.

![Eight families for the additional indices.](working-notes/lucas-frontier/sieve/sample-coverage.svg)

**Four further index calculations.** At [32](working-notes/lucas-frontier/sieve/thirty-two.md) and [40 and 60](working-notes/lucas-frontier/sieve/forty-sixty.md), the sampled slope has to be a negative rational square. At [48](working-notes/lucas-frontier/sieve/forty-eight.md), two curves give incompatible congruences. These proof drafts allow both discriminant signs. The [checks at 32](working-notes/lucas-frontier/sieve/independent-32.md) and [40 and 60](working-notes/lucas-frontier/sieve/independent-4060.md) recompute the finite certificates. Lean verifies the [numerator invariant](working-notes/lucas-frontier/sieve/Numerator48.lean) from explicit arithmetic inputs.

![The final residue test at 32.](working-notes/lucas-frontier/sieve/thirty-two.svg)

![The new residue tests at 40 and 60.](working-notes/lucas-frontier/sieve/forty-sixty.svg)

![Two conflicting tests of one numerator.](working-notes/lucas-frontier/sieve/forty-eight.svg)

**Squarefree indices under sampling.** The [Lean reduction](working-notes/lucas-frontier/sieve/sample-boundary.md) works for one fixed sequence, even when sampling changes the coefficient class. The [quarter-interval proof draft](working-notes/lucas-frontier/sieve/sampled-quarter.md) covers every $2^c p^a q^b>30$ with odd primes $p<q\le104976$ and nonnegative exponents when $Q\equiv2\bmod4$, for either sign of the discriminant. Lean checks parts of the interval argument.

![The same index can reduce to 54 or 36.](working-notes/lucas-frontier/sieve/sample-boundary.svg)

![Odd positions and quarter intervals.](working-notes/lucas-frontier/sieve/sampled-quarter.svg)

**One of the 28 additional indices.** The [proof draft at 36](working-notes/lucas-frontier/sieve/thirty-six.md) uses two elliptic curves, 5-adic heights and a finite sieve for all admissible coefficients. Its [conditional Lean consequence](working-notes/lucas-frontier/sieve/SampleBoundary.lean) covers every $2^a3^b$ with both exponents at least two. The arithmetic proof needs independent review.

![The sieve leaves three classes.](working-notes/lucas-frontier/sieve/thirty-six.svg)

**Testing a new factor against older primes.** The [trace-polynomial calculation](working-notes/lucas-frontier/sieve/trace-transfer.md) gives sufficient conditions at $Hq^b$ for all positive $b$ with any coefficient parity and either root type. Here four primes certify every exponent at $75\cdot677^b$ for $P=2,Q=5$.

![The signs of 677 miss all four rows.](working-notes/lucas-frontier/sieve/trace-transfer.svg)

**Keeping both signs under sampling.** For $Q\equiv2\bmod4$, [the full sign calculation](working-notes/lucas-frontier/sieve/full-quarter.md) extends several unbounded families to every exponent on two, including some products of three and four odd primes with unrestricted positive exponents. Its [single-prime test](working-notes/lucas-frontier/sieve/singleton-spectrum.md) can lose information, as the example at 17 shows.

![Two parity counts disagree.](working-notes/lucas-frontier/sieve/full-quarter.svg)

![The two weight thresholds at 17.](working-notes/lucas-frontier/sieve/singleton-spectrum.svg)

**Toward removing the bound on the larger prime.** The [interval argument](working-notes/lucas-frontier/sieve/interval-rank.md) and [sharper covering proof](working-notes/lucas-frontier/sieve/rank-cover.md) show that a nonconstant sum of a fixed number of binary intervals modulo $q$ needs rank at least a constant times $\sqrt q$ under multiplicative shifts. The missing step for the Lucas application is a sufficiently small upper bound on the dimension allowed by the sign equations.

![Four rows with unique coordinates.](working-notes/lucas-frontier/sieve/interval-rank.svg)

![A basis must cover the union.](working-notes/lucas-frontier/sieve/rank-cover.svg)

**Two odd primes, every positive exponent.** For $Q\equiv2\bmod4$, the [sparse difference draft](working-notes/lucas-frontier/sieve/sparse-steps.md) covers $p^a q^b$ and $2p^a q^b$ above 30 for every odd prime pair $p<q\le104976$. It also gives a period criterion with no size cap. The finite check concerns the signs shared by all exponents.

![Counting partners on different lines.](working-notes/lucas-frontier/sieve/sparse-steps.svg)

**Three comparable primes.** [Descent through the divisors](working-notes/lucas-frontier/sieve/endpoint-descent.md) gives a second way to handle overlapping endpoints. For $Q\equiv2\bmod4$ one example is $65003^a65011^b65537^c$ and twice that index for all positive exponents. The general criterion retains restrictions on the largest prime and on coincidences among residue classes.

![Incompatible intervals at two prime divisors.](working-notes/lucas-frontier/sieve/endpoint-descent.svg)

**More Lucas sign tests, proof drafts.** For $Q\equiv2\bmod4$, [short rotations](working-notes/lucas-frontier/sieve/small-rotation.md) weaken the condition on powers of two. For example every smaller odd prime works with $q=26874031$ at $p^a q^b$ and twice that index, for arbitrary positive exponents.

![Three rotations.](working-notes/lucas-frontier/sieve/small-rotation.svg)

[Counting overlapping endpoints](working-notes/lucas-frontier/sieve/overlap-groups.md) allows the largest prime to be smaller than the product of the others under a quotient size condition. [Comparing translated residue classes](working-notes/lucas-frontier/sieve/translated-polynomial.md) completes a four-prime example for all exponents.

![Counting orbits.](working-notes/lucas-frontier/sieve/overlap-groups.svg)

![Translating a residue class.](working-notes/lucas-frontier/sieve/translated-polynomial.svg)

[Complex roots for other coefficients](working-notes/lucas-frontier/sieve/coefficient-signs.md) gives necessary angle bounds for failure with even $P$, $4\mid Q$, or both coefficients odd. These require a congruence and a sufficiently large prime power relative to the other primes.

![Comparing blocks after translation.](working-notes/lucas-frontier/sieve/coefficient-signs.svg)

**Lehmer sequences.** The [extension beyond Lucas sequences](working-notes/lucas-frontier/sieve/lehmer-support.md) gives the same density-one conclusion for prime sets. A stronger bound on multiples still needs extra hypotheses. The example below shows where one proof loses the information it needs.

![Splitting both places in a larger field can reduce a positive height gap to zero.](working-notes/lucas-frontier/sieve/lehmer-support.svg)

**Back to domino widths.** The [Pell application](working-notes/lucas-frontier/sieve/support-domino.md) asks when every width generated by one set of primes has an irreducible Stanley polynomial. For odd $n>1$ with $\operatorname{rad}(n)\le10^6$, the draft and a finite calculation give irreducibility at width $n-1$ exactly when $7$ does not divide $n$. The exponents are unbounded. This concerns the explicit denominator before cancellation.

![All widths from powers of 3 and 5 pass. Adjoining 7 gives a failing width.](working-notes/lucas-frontier/sieve/support-domino.svg)

**A second argument for exponents at least two.** Fix any coprime nondegenerate Lucas sequence, real or complex. [A new proof draft](working-notes/lucas-frontier/sieve/supports.md) gives a witness for every index built from a given set of primes with all exponents at least two, apart from a density-zero set of prime sets ordered by their product. A single unsuccessful exponent choice counts against the entire set.

![One qualifying support covers an entire grid of exponents.](working-notes/lucas-frontier/sieve/supports.svg)

The [cyclic-field proof](working-notes/lucas-frontier/sieve/aligned.md) gives a positive proportion of moving primes for **every** real-root sequence at prime squares. It splits the cyclotomic factor and matches signs between two pieces at a time. Both proofs await independent external review.

![Aligning one column forces some pair of rows to agree on more than half the weight.](working-notes/lucas-frontier/sieve/aligned.svg)

**Squareful indices.** A [coefficient density argument](working-notes/lucas-frontier/sieve/coefficient-density.md) gives witnesses at every sufficiently large squareful index for almost every real-root sequence in the boxes $|P|\le B$, $|Q|\le B^2$. The threshold may depend on the sequence. For complex roots an old prime can still intervene.

![A divisor near the square root forces two large primes into restricted ranges.](working-notes/lucas-frontier/sieve/coefficient-density.svg)

For individual sequences, a [determinant identity](working-notes/lucas-frontier/sieve/normal.md) gives exact Padé approximations to every order when the linear coefficient under the square root is odd and the constant is one.

![Only one choice of rows has the lowest valuation.](working-notes/lucas-frontier/sieve/normal.svg)

A [second proof in Lean](working-notes/lucas-frontier/sieve/normal-lean.md) reduces the determinant to Pascal’s triangle. It extends the formula to rational powers under an explicit prime condition. The formalization covers the approximations and their coefficient bounds. The height arguments applying them to Lucas sequences remain on paper.

![Row subtraction in the scaled matrix recovers the determinant modulo two.](working-notes/lucas-frontier/sieve/normal-lean.svg)

The [two-ended argument](working-notes/lucas-frontier/sieve/reciprocal.md) applies to all sufficiently large squareful indices for $(P,Q)=(46,429)$ and $(18,5)$ among other real examples. It bounds the possible failures among squareful indices up to $X$ by $O_{P,Q}(X^{3/10})$ for complex roots with $Q$ a prime power.

![Matching the signs at both ends for roots 33 and 13.](working-notes/lucas-frontier/sieve/reciprocal.svg)

The [complex-root Padé argument](working-notes/lucas-frontier/sieve/complex-pade.md) covers the same range except for specified returns of the largest prime. Among cube-full indices through $X$, the draft bounds possible failures by $O(X^{4/21})$, compared with at least $\lfloor X^{1/3}\rfloor$ cubes.

![Weights of the two prime powers in 36.](working-notes/lucas-frontier/sieve/complex-pade.svg)

The [quarter-turn proof](working-notes/lucas-frontier/sieve/old-turn.md) rules out some of those returns by a condition on the largest prime alone.

![A square lattice relates additive and multiplicative symmetries of the signs.](working-notes/lucas-frontier/sieve/old-turn.svg)

For cube-full indices, the [lower-level argument](working-notes/lucas-frontier/sieve/small-orbits.md) only requires that some power of two be $-1$ modulo the odd part of $q-1$, where $q$ is the largest prime. It also allows some further exceptions to this order test by grouping several positions.

![Two short shifts isolate one of three positions.](working-notes/lucas-frontier/sieve/small-orbits.svg)

The [extension to growing orbits](working-notes/lucas-frontier/sieve/growing-orbits.md) gives a quantitative test. It also explains why 751 returning from index 125 forces a new prime of odd valuation at every $125\cdot751^a$ with $a\ge2$ under the complex-root hypotheses.

![No two rows in the test at 751 are exact opposites.](working-notes/lucas-frontier/sieve/growing-orbits.svg)

For complex roots with $Q\not\equiv2\pmod4$, a large failure requires [at least a constant times $\varphi(n)/\sqrt n$ independent missing unit sign patterns](working-notes/lucas-frontier/sieve/first-jumps.md). A separate [test with a growing number of negative signs](working-notes/lucas-frontier/sieve/growing-signs.md) allows up to $c\log n/\log\log n$ negatives for sufficiently small sequence-dependent $c$. For $Q\equiv2\pmod4$ these tests concern simultaneous failures of two distinct normalized sequences.

![First jumps give independent sign patterns.](working-notes/lucas-frontier/sieve/first-jumps.svg)

![One step changes exactly one sign.](working-notes/lucas-frontier/sieve/growing-signs.svg)

At [prime squares and twice prime squares](working-notes/lucas-frontier/sieve/square-index.md), a second Padé argument gives eventual witnesses for real sequences meeting a divisor condition. This includes all sufficiently large $|P|$ at each fixed $Q$.

![The prime-square test compares the least guaranteed weight with three quarters.](working-notes/lucas-frontier/sieve/square-index.svg)

[Lean verifies the two approximations](working-notes/lucas-frontier/sieve/pade-lean.md) in the prime-square proof, including coefficient sizes and simultaneous local error bounds. The global argument remains on paper.

![At p equal to five the determinant has one nonzero term.](working-notes/lucas-frontier/sieve/pade-lean.svg)

The [self-pairing argument](working-notes/lucas-frontier/sieve/self-pairing.md) gives an alternative test for **all complex-root coefficient classes**. For example, take indices with a bounded number of prime factors. If some power of two is $-1$ modulo the odd part of the exponent of the unit group modulo sign, all sufficiently large such indices have witnesses. The power may vary with the index.

![Equal entries in opposite positions give a short parity relation.](working-notes/lucas-frontier/sieve/self-pairing.svg)

[Lean checks the one-variable polynomial step](working-notes/lucas-frontier/sieve/star-lean.md). The proof for several cyclic factors and the application to Lucas sequences are on paper.

![The first nonzero term in a truncated polynomial controls its product.](working-notes/lucas-frontier/sieve/star-lean.svg)

For $Q\equiv2\pmod4$ and complex roots, let $p$ be the least repeated prime of $n$. A unit with a bounded positive number of negative signs at $n/p$ suffices for eventual witnesses. The [moving interval proof](working-notes/lucas-frontier/sieve/moving-cutoffs.md) treats a cutoff that changes with $p$. It uses a different argument at fixed repeated primes.

![One jump survives cancellation in a sum of translated intervals.](working-notes/lucas-frontier/sieve/moving-cutoffs.svg)

The [reflected-grid proof](working-notes/lucas-frontier/sieve/reflected-grids.md) excludes the remaining cutoffs. It bounds how often a long string of bits can have two different continuations.

![A short binary word illustrating the entropy bound.](working-notes/lucas-frontier/sieve/reflected-grids.svg)

The [quantitative version](working-notes/lucas-frontier/sieve/growing-cutoffs.md) allows the number of negative signs at $m=n/p$ to grow as $c\sqrt{\log m/\log\log m}$ for sufficiently small $c$.

![One progression isolates a single change of sign.](working-notes/lucas-frontier/sieve/growing-cutoffs.svg)

The [character refinement](working-notes/lucas-frontier/sieve/partial-characters.md) restricts the rank calculation to certain components of the unit signs.

![One leading term yields 21 independent products in a space of dimension 32.](working-notes/lucas-frontier/sieve/partial-characters.svg)

The [interval argument](working-notes/lucas-frontier/sieve/sparse-signatures.md) gives another sufficient condition for complex roots. If $Q\not\equiv2\pmod4$ and a unit in the real cyclotomic field has between 1 and a fixed number of negative conjugates, all sufficiently large such indices have witnesses. When $Q\equiv2\pmod4$, two different normalized sequences cannot keep failing together on these indices.

![A jump in interval parity survives at an irrational boundary.](working-notes/lucas-frontier/sieve/sparse-signatures.svg)

The [signature survey](working-notes/lucas-frontier/sieve/sign-distance.md) found a unit with at most four negative signs at all 980 products of two distinct odd primes through 5000. A larger example with twelve primes needs at least sixteen within the tested family of units. It does not contradict the Lucas conjecture.

![Four independent parity constraints force at least sixteen marked positions.](working-notes/lucas-frontier/sieve/sign-distance.svg)

The first result uses the [third](working-notes/lucas-frontier/sieve/thirds.md) and [sixth](working-notes/lucas-frontier/sieve/sixths.md) intervals, [digit recovery](working-notes/lucas-frontier/sieve/lifted-digits.md) and [base two](working-notes/lucas-frontier/sieve/two-base.md). At the boundary $U_{13}(1,2)=-1$.

![The prime-power threshold is strict.](working-notes/lucas-frontier/sieve/linear.svg)

At a doubled index the angle can land in either of two halves. A second comparison rules out the wrong half. The [Lean check of the doubling obstruction](working-notes/lucas-frontier/sieve/dyadic-lean.md) handles both cutoffs for all primes at least seven using [transposition](working-notes/lucas-frontier/sieve/PrefixTranspose.lean). The arithmetic descent remains a paper argument.

![Two tests for distinguishing an interval under doubling.](working-notes/lucas-frontier/sieve/dyadic-lean.svg)

![Doubling and comparing the two halves at 28.](working-notes/lucas-frontier/sieve/mixed-binary.svg)

[Lean also checks a filtered doubling test](working-notes/lucas-frontier/sieve/dyadic-sieve.md) with extra primes satisfying explicit orbit conditions. The paper argument excludes a wrong cutoff under those conditions. The preceding reduction to two cutoffs remains open in that generality.

![Filtering out further primes can preserve or erase the test.](working-notes/lucas-frontier/sieve/dyadic-sieve.svg)

At $4p$ for $Q\equiv2\pmod4$ a single unit suffices.

![The Lucas factor and the test unit have disjoint negative signs in the middle case.](working-notes/lucas-frontier/sieve/four-prime.svg)

The general large-exponent proof keeps the cofactor in [the character calculation](working-notes/lucas-frontier/sieve/cofactor-derivation.md) and [rules out cancellation between rows](working-notes/lucas-frontier/sieve/weighted-chain.md).

![The allowed cofactor grows with the power of three.](working-notes/lucas-frontier/sieve/large-layer.svg)

For a changing odd part the [sign test](working-notes/lucas-frontier/sieve/moving.md) looks for a short relation. In a search over 980 products of two distinct odd primes through 5000, 952 passed at weight at most four. This is a count of sufficient tests, not a density theorem or a check of the Lucas claim at those small indices.

![Four positions for the odd part 91.](working-notes/lucas-frontier/sieve/moving.svg)

[One circular unit and its translates](working-notes/lucas-frontier/sieve/relative.md) decide a relative rank condition. [Finite primes](working-notes/lucas-frontier/sieve/auxiliary.md) can give information when the real signs fall short.

![A comparison of the two ranks at conductor 252.](working-notes/lucas-frontier/sieve/relative.svg)

![An extra finite prime at conductor 29.](working-notes/lucas-frontier/sieve/auxiliary.svg)

[Lean verifies the finite group actions](working-notes/lucas-frontier/sieve/fixed-actions.md). The arithmetic deductions above remain on paper.

![An odd-order linear map on seven nonzero vectors.](working-notes/lucas-frontier/sieve/fixed-actions.svg)

**Lucas sequences · Arbitrary exponents on a fixed set of primes**

The [earlier Faltings argument](working-notes/smooth/smooth.md) gives a threshold uniform over coefficients for each fixed finite support. The [alternative proof](working-notes/lucas-frontier/sieve/fixed-primes.md) uses symmetries that also help when the support varies. The [height argument](working-notes/lucas-frontier/sieve/free-prime.md) already handles fixed multiples of a growing prime. [Granville’s question](https://arxiv.org/abs/1212.6306) asks for one eventual threshold per sequence over **all** indices. It remains open here.

![Bounding the odd exponents first leaves a single tower at two.](working-notes/lucas-frontier/sieve/fixed-primes.svg)

The [square-class argument](working-notes/lucas-frontier/sieve/class-growth.md) explains why a failure forces many independent unramified extensions.

![Four conjugate factors would form a square.](working-notes/lucas-frontier/sieve/class-growth.svg)

For complex roots [inverse powers of two](working-notes/lucas-frontier/sieve/dyadic.md) test the signs directly at prime conductors. The earlier [angle ranges](working-notes/lucas-frontier/sieve/sectors.md) were sufficient conditions before the full prime-power argument above.

![Two parity changes modulo 29.](working-notes/lucas-frontier/sieve/dyadic.svg)

![Sufficient angle ranges for both indices.](working-notes/lucas-frontier/sieve/sectors.svg)

The [orbit argument](working-notes/lucas-frontier/sieve/orbit-mask.md) trades a sign rank condition for a size condition. The [rotation argument](working-notes/lucas-frontier/sieve/central.md) removes the central exception in the two-level test.

![Orbit parity can miss two classes.](working-notes/lucas-frontier/sieve/orbit-mask.svg)

![Two allowed positions rotate outside the set.](working-notes/lucas-frontier/sieve/central.svg)

[Lean checks nine declarations](working-notes/lucas-frontier/sieve/periodic-words.md) about the periodic filter and cutoff recovery. The new arithmetic proofs remain on paper. Ian Doxsee used Astra 6.3 extensively.

![Two shifts isolate one permitted position.](working-notes/lucas-frontier/sieve/periodic-words.svg)

**Lucas sequences · Where the real and complex cases meet**

[Progress table and proof status](working-notes/lucas-frontier/sieve/checkpoint-returns.md). A [returning prime](working-notes/lucas-frontier/sieve/return-rank.md) of first index $H$ forces a new prime at every $Hq^e\ge13$ in the real-root family under the stated hypotheses. At $3\cdot2689^e$ the new drafts cover both $(392,391)$ and all coprime complex-root pairs with $Q\equiv2\pmod4$, for every $e\ge1$.

![Pell indices with first occurrence and returns of 5.](working-notes/lucas-frontier/sieve/return-rank.svg)

The [angle test](working-notes/lucas-frontier/sieve/angle-lock.md) covers arbitrary cofactors under an explicit size and sign rank condition. The same residue pattern recurs throughout the argument.

![Only the two endpoints agree in this example of a periodic residue filter.](working-notes/lucas-frontier/sieve/angle-lock.svg)

A [separate argument at two levels](working-notes/lucas-frontier/sieve/separated.md) gives three excluded ranges of angles in a repeated-prime case without a sign rank assumption.

![Three gaps at a proper lower level.](working-notes/lucas-frontier/sieve/separated.svg)

**Lucas and Lehmer sequences · All exponents at once, for almost every prime tuple**

Fix a coprime nondegenerate sequence with complex roots, a multiplier $M\ge1$ and any number $r\ge1$ of prime bases. Our [proof draft](working-notes/lucas-frontier/sieve/rotation-cube.md) gives a new prime of odd valuation outside the discriminant at **every** $M p_1^{a_1}\cdots p_r^{a_r}$ with $a_i\ge1$ for almost every tuple of distinct primes through $X$. [Lean](working-notes/lucas-frontier/sieve/RotationCube.lean) checks the sign identity. The number theory and density estimate await independent review. Exceptional tuples remain possible.

![Four rotated residue pairs give a negative product.](working-notes/lucas-frontier/sieve/rotation-cube.svg)

A [further draft](working-notes/lucas-frontier/sieve/growing-cube.md) allows up to $\kappa\log\log X$ bases, all their nonempty subsets, and every multiplier through $(\log X)^\nu$ simultaneously, for sufficiently small positive constants. [Lean checks the rotations and exclusion](working-notes/lucas-frontier/sieve/RotationTable.lean) for general sign tables. The analytic estimates are on paper.

![Counting short gaps among the reduced residues protects both signs as the multiplier grows.](working-notes/lucas-frontier/sieve/growing-cube.svg)

**Lucas sequences · A returning prime forces two signs**

When the largest prime $q$ is repeated in the index and has odd valuation in its cyclotomic factor, the [returning-prime draft](working-notes/lucas-frontier/sieve/return-quarters.md) predicts a quadrant at successive powers of $q$. The test applies to complex roots under the stated support and coefficient hypotheses. [Lean](working-notes/lucas-frontier/sieve/HalfProjection.lean) checks the parity argument. The arithmetic comparison is a paper proof.

![A missing witness would force both signs positive, whereas both are negative.](working-notes/lucas-frontier/sieve/return-quarters.svg)

**Lucas sequences · How to reuse one Jacobi test**

[Lean-checked results](working-notes/lucas-frontier/sieve/mixed-tower.md) give a transfer rule for any number of repeated primes and three explicit families covering every $p^a q^b$ with $a,b\ge1$ under residue and divisibility conditions. They also cover every power of an odd inert prime for real roots.

![Four terms give a reusable negative sign in the example with P equal to 4 and Q equal to 3.](working-notes/lucas-frontier/sieve/mixed-tower.svg)

**Lucas and Lehmer sequences · Fewer exceptional primes**

For complex roots, a [shared exponent period](working-notes/lucas-frontier/sieve/tower-subgroup.md) gives a proposed bound of $O(X^{1-c})$ for some absolute $c>0$ on prime bases failing at any power. It also permits multiplication by any power of two from a fixed finite list. The analytic estimates await independent review.

![The test modulo seven rejects one member of each opposite pair.](working-notes/lucas-frontier/sieve/tower-subgroup.svg)

**Lucas and Lehmer sequences · One set of primes for every exponent**

For any fixed coprime nondegenerate sequence with complex roots, our [proof draft](working-notes/lucas-frontier/sieve/tower-signs.md) gives a new prime outside the discriminant of odd valuation at **every power** of almost every prime $p$. The same set of primes can cover every $2^b p^a$ with $a\ge1$ and $0\le b\le B$ for any fixed $B$. This still allows infinitely many exceptional primes. Both the argument and the quantitative estimate await independent review.

![Why two signs certify every power of 43 for the sequence with P equal to 1 and Q equal to 2.](working-notes/lucas-frontier/sieve/tower-signs.svg)

**Real roots · What information do the Jacobi symbols retain?**

For coprime coefficients with $P>0$, $P^2>4Q$, $Q\ne0$ and either $P$ even or $4\mid Q$, a [table of symbols](working-notes/lucas-frontier/sieve/jacobi-table.md) treats any odd index with at least two distinct prime factors. It reduces all the Lucas term tests away from multiples of the index to one entry per distinct prime, including subscripts with common factors. The paper argument builds on Granville’s Corollaries 6.3–6.4.

![The fifteen possible residues give a simple pattern of Jacobi symbols in the Pell example.](working-notes/lucas-frontier/sieve/jacobi-table.svg)

**Lucas sequences · Every squarefree index above 30 in one complex-root family**

A [proof draft](working-notes/lucas-frontier/sieve/squarefree-complete.md) gives a new prime outside the discriminant with odd exponent whenever $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$, $P^2<4Q$, and the index is squarefree and greater than 30. The example $P=1,Q=2$ fails at 30. The number of prime factors is unrestricted. Lean verifies the final counting contradictions for [one missing position](working-notes/lucas-frontier/sieve/MissingBlock.lean) and [one extra position](working-notes/lucas-frontier/sieve/ReturnBlocks.lean), conditional on the arithmetic inputs.

![A missing or extra position leaves the sign count even when the arithmetic requires odd parity.](working-notes/lucas-frontier/sieve/squarefree-complete.svg)

**A second check using the angle between the roots**

For the same coefficients and at least three distinct odd prime factors at a squarefree index, the [angle comparison](working-notes/lucas-frontier/sieve/quarter-return.md) treats a largest prime congruent to 1 modulo 4. Two tests of the same angle put it in opposite halves.

![The paired sign tests and the Jacobi test impose incompatible halves.](working-notes/lucas-frontier/sieve/quarter-return.svg)

**Lucas and Lehmer sequences · Prime powers with arbitrary exponents**

For a fixed coprime nondegenerate sequence and any chosen exponent $a\ge1$, a [sieve argument](working-notes/lucas-frontier/sieve/power-box.md) bounds the number of exceptional primes $p\le X$ at $p^a$ by $O(X^{7/10}\log X)$. The bound is uniform in $a$. It also treats a fixed number of varying primes. A different exponent could fail at each prime, so this still leaves a gap to Granville’s conjecture.

![Small fractional multipliers control the character sum even for large exponents.](working-notes/lucas-frontier/sieve/power-box.svg)

**What if the sequence itself varies?**

Fix the allowed prime divisors of $Q$ and of the index $n$. A [height argument](working-notes/lucas-frontier/sieve/uniform-gcd.md) proposes that only finitely many triples of parameters and index can have new prime exponents with gcd different from one, including the empty list. It requires $\varphi(n)\ge4$ for Lucas sequences and $\varphi(n)\ge6$ for Lehmer sequences. Both thresholds have counterexamples below them.

![The ratio of two trace factors approaches one when their common input becomes large.](working-notes/lucas-frontier/sieve/uniform-gcd.svg)

**Lean · Removing the old primes**

The [formal reductions](working-notes/lucas-frontier/sieve/valuations.md) apply to coprime Lucas sequences of either discriminant sign with no vanishing positive term. If $p$ avoids the discriminant, absence of an odd-exponent witness at $p^a$ is equivalent to the absolute quotient by the preceding term at $p^{a-1}$ being a square.

![At Pell index nine, dividing by the third term leaves the new prime 197.](working-notes/lucas-frontier/sieve/valuations.svg)

[Research checkpoint and reproducible checks](working-notes/lucas-frontier/sieve/checkpoint-blocks.md). Ian Doxsee used Astra 6.3 extensively in these drafts. The older entries below record intermediate results and their scope at the time of writing.

**Lucas and Lehmer sequences · One large prime, either sign of the discriminant**

Fix any coprime nondegenerate sequence and any positive integer $M$. Our [height argument](working-notes/lucas-frontier/sieve/free-prime.md) gives a proposed effective threshold beyond which **every prime $p$ works at index $Mp$**. Here “works” means a new prime outside the discriminant appears with odd exponent. It also treats sufficiently large indices $n$ with $\operatorname{rad}(n)\le c\log n/\log\log n$ for a sequence-dependent $c>0$. The radical counts each prime factor once. [Lean](working-notes/lucas-frontier/sieve/OrderDrop.lean) checks the local order calculation. The height estimates remain on paper.

![At index 15p the lower order can only be 15 after excluding the bad primes.](working-notes/lucas-frontier/sieve/free-prime.svg)

[Three trace roots](working-notes/lucas-frontier/sieve/trace-height.md) give an effective finiteness argument even as the coefficients vary, when the allowed prime factors of $n$ and $Q$ are fixed and $\varphi(n)\ge6$.

![A cubic equation comes from three conjugate trace roots.](working-notes/lucas-frontier/sieve/trace-height.svg)

[Bounding the common exponent](working-notes/lucas-frontier/sieve/gcd-height.md) strengthens the fixed-multiplier and fixed-prime-support conclusions. Eventually the new valuations have greatest common divisor one. This still leaves the general question open, including squares of arbitrarily large primes for general coefficients.

![The lists 3,9 and 3,5 illustrate the difference between odd exponents and a greatest common divisor of one.](working-notes/lucas-frontier/sieve/gcd-height.svg)

**Lucas sequences · Three odd primes and their doubles**

For coprime nonzero coefficients with $Q\equiv2\pmod4$ and $P^2<4Q$, the [new Jacobi comparison](working-notes/lucas-frontier/sieve/shifted-jacobi.md) gives a proposed proof for every product of three distinct odd primes and its double. The [earlier filtered proof](working-notes/lucas-frontier/sieve/trifast.md) already covers the case containing 3. The new argument replaces its finite search with sign comparisons and gives further restrictions with more prime factors. [Lean](working-notes/lucas-frontier/sieve/TripleSquare.lean) now derives the earlier factor-of-three restriction from the signed square and local inputs. The new comparison uses the earlier squarefree and level-3 arguments and remains on paper.

![The two remaining congruence classes lead to incompatible signs or incompatible angle bounds.](working-notes/lucas-frontier/sieve/shifted-jacobi.svg)

The separate [quadratic test at 3s](working-notes/lucas-frontier/sieve/decode3.md) recovers both upper rows from the lower answers and one bit for ordinary targets. It is useful for cofactors with more primes. Its unbounded consistency question remains open.

![The two rows differ only on the middle third.](working-notes/lucas-frontier/sieve/decode3.svg)

**Lucas sequences · Why 3 matters**

Our [two-quotient argument](working-notes/lucas-frontier/sieve/triple.md) gives a proposed proof for every squarefree index with at least two odd prime factors and no factor of 3, for coprime coefficients with $Q\equiv2\bmod4$ and $P^2<4Q$. Without a new prime of odd valuation, two Lucas quotients would have to be ordered both ways. Lean verifies the contradiction from the character and residue inputs. The derivation of those inputs remains on paper.

![Two opposite orders for the Lucas quotients](working-notes/lucas-frontier/sieve/triple.svg)

For the remaining composite cofactors, the [two-direction test](working-notes/lucas-frontier/sieve/dual.md) reduces to one direction at products $3s$. [Polynomial elimination](working-notes/lucas-frontier/sieve/split3.md) halves the number of unknowns at every cutoff. The [middle](working-notes/lucas-frontier/sieve/center3.md), [third and quarter](working-notes/lucas-frontier/sieve/quarterrank.md) cutoffs have additional restrictions. Two independent calculations exclude every eligible pair through product 2,000. The unbounded problem is open.

![Fixing the residue modulo s leaves exactly two possible targets](working-notes/lucas-frontier/sieve/dual.svg)

[Which parity vectors can really occur?](working-notes/lucas-frontier/sieve/realization.md) Two exact examples pass at 15 and fail at 21. A construction explains how much freedom remains when we retain only one divisor, even after [local square tests](working-notes/lucas-frontier/sieve/circle.md).

![The same selected positions pass at 15 and fail at 21](working-notes/lucas-frontier/sieve/realization.svg)

**Lucas sequences · What does one zero tell us?**

[Lean verifies the exact recognition test](working-notes/lucas-frontier/sieve/pair_zero.md) for every pair of distinct odd primes. A single position can force two columns to agree in any one chosen row. Matching the rest of the table is essential. The initial range through 1,200 included a useful false positive at 77 for one direction.

![Two intervals leave just one gap at product 77](working-notes/lucas-frontier/sieve/pair_zero.svg)

The [quarter-cutoff argument](working-notes/lucas-frontier/sieve/pair_zero.md#the-quarter-cutoff) rules out both exceptional signs for every pair. When one prime is 3 it rules out the ordinary targets as well. This also removes the quarter cutoff in the system for any odd squarefree composite cofactor.

![Five identities remove the last 192 residue classes at the quarter cutoff](working-notes/lucas-frontier/sieve/pair_quarter.svg)

The [short-relation theorem](working-notes/lucas-frontier/sieve/pair_sparse.md) explains why a few selected equations rarely suffice as both primes grow. For any fixed row limit the fraction of cutoffs allowing even one such cancellation tends to zero.

![Fraction of cutoffs with a cancellation of at most three rows](working-notes/lucas-frontier/sieve/pair_sparse.svg)

**Lucas sequences · Two columns reveal the missing residue**

Arrange the required answers in a table for two distinct odd primes. [The table has full row rank](working-notes/lucas-frontier/sieve/pair_transport.md) for every pair and both exceptional signs. For ordinary targets, two columns tell us which residue to use once we know the other. At product 77 a sum of three targets passes all the linear checks, showing why selecting exactly one matters. The general exclusion remains open.

![Two columns expose three selected positions at product 77](working-notes/lucas-frontier/sieve/pair_transport.svg)

**Lucas sequences · When do two lower equations agree?**

The [interval operator theorem](working-notes/lucas-frontier/sieve/pair_glue.md) applies to every pair of distinct odd primes. Once each lower level can be solved separately with the prescribed upper output, at most one extra bit decides whether they can be solved together. Lean verifies the criterion even in singular cases. The unrestricted claim about the specific Lucas targets remains open.

![The mixed pair at 65 passes both parity checks but cannot occur](working-notes/lucas-frontier/sieve/pair_glue.svg)

**Lucas sequences · Testing two factors at a time**

The [joint test](working-notes/lucas-frontier/sieve/pair_span.md) covers an unbounded family. Take an odd squarefree index $N=hq$ with largest prime $q$. If two distinct prime factors of $h$ have product between 21 and 300, the draft gives a prime appearing for the first time with odd exponent at $N$, and another at $2N$. It assumes coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. The [Lean proof](working-notes/lucas-frontier/sieve/pair-lean.md) rules out the paired floor and inverse equations through product 300. The arithmetic implication from a missing prime to these equations remains a draft.

The [unrestricted investigation](working-notes/lucas-frontier/sieve/pair_fold.md) checks all 115 eligible pairs through product 600 in Python. Lean also rules out every cutoff whenever $19\mid h$ and $h/19\equiv\pm3\pmod{19}$, without a product bound. The assertion for every pair remains open.

![Two identical rows require opposite targets at level 19](working-notes/lucas-frontier/sieve/pair19.svg)

![The same twelve position counts must meet three sets of equations](working-notes/lucas-frontier/sieve/pair_span.svg)

**Lucas sequences · Closing the gap at 105**

For coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [paired test](working-notes/lucas-frontier/sieve/bridge.md) gives a proposed proof for **every prime $q>105$** at both $105q$ and $210q$. It removes the last possible exceptions left by the smaller-field density bound below. More generally, the calculation treats every odd cofactor from 11 through 2,999 when $q$ is congruent to $1$ or $-1$ modulo that cofactor. There is no upper bound on the prime.

![Twelve tests eliminate all candidate pairs at cofactor 105](working-notes/lucas-frontier/sieve/bridge.svg)

**Lucas sequences · How far can the sign tests go?**

These five results concern the Lucas sequence $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$ with coprime nonzero $P,Q$, $Q\equiv2\bmod4$ and $P^2<4Q$. We want a prime outside the discriminant that first appears at a given index and has odd exponent there. The [general conjecture](https://arxiv.org/abs/1212.6306) remains open. These are working drafts for review.

**How much can smaller fields decide?** For an odd squarefree composite $h$, [one equation on all units](working-notes/lucas-frontier/sieve/projections.md) bounds the frequency of possible failures at $hq$ or $2hq$ as the prime $q$ varies, even allowing the coefficients to change. For $h=105$ and primes $q\equiv209\bmod420$, [exactly 27 in 32,768](working-notes/lucas-frontier/sieve/projcount.md) survive this equation in the limit. Actual failures could be rarer or absent.

![The exact count of passing characters at 105](working-notes/lucas-frontier/sieve/projections.svg)

**When do other primes cancel the test?** The [weighted criterion](working-notes/lucas-frontier/sieve/uniformop.md) allows repeated primes previously excluded, including 257. For example, take $N=257^a M$ with $a\ge2$ and $M>1$ odd with up to 98 distinct prime factors, each of order 256 modulo 257. The argument gives the required prime at both $N$ and $2N$.

![The total cost of other prime factors when 257 repeats](working-notes/lucas-frontier/sieve/uniformop.svg)

**Can more multipliers always detect a contradiction?** [One family of cutoffs](working-notes/lucas-frontier/sieve/adaptive.md) passes a growing list of tests, even after shifting by powers of the cofactor in both directions. This identifies a limitation of one projection. It gives no counterexample to the conjecture.

![Two families of shifts handled by one cutoff](working-notes/lucas-frontier/sieve/adaptive.svg)

**What happens at higher prime powers?** The [chain argument](working-notes/lucas-frontier/sieve/towerupper.md) lowers the exponent sufficient for full rank of the new signs at many primes. It gives a separate bound at the square under extra arithmetic hypotheses.

![Sufficient exponents at 257 and 1093](working-notes/lucas-frontier/sieve/towerupper.svg)

**What has Lean checked?** [One cutoff for all sine-unit tests](working-notes/lucas-frontier/sieve/even-comparison.md) gives the arithmetic comparison for every odd conductor above three, including tests at its divisors. The step from a missing prime to the restricted factorization and the density count remain outside this formalization.

![Two choices of index at conductor 15](working-notes/lucas-frontier/sieve/even-comparison.svg)

**Lucas sequences · One repeated prime and arbitrarily many other primes**

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [new criterion](working-notes/lucas-frontier/sieve/support.md) gives a prime appearing for the first time to odd order at both $N$ and $2N$ for a family of odd indices $N$ with **no bound on the number of prime factors**. For example, take any power of 7 from the second onward and multiply it by any nonempty product of odd primes congruent to 2, 3, 4 or 5 modulo 7. The general test passed for 663 choices of the repeated prime. [Lean](working-notes/lucas-frontier/sieve/ShiftProducts.lean) checks the algebra that makes the number of other primes irrelevant.

![Allowed residues for other prime factors when 7 or 13 repeats](working-notes/lucas-frontier/sieve/support.svg)

**Lucas sequences · A limit of fixed tests**

A [new limitation argument](working-notes/lucas-frontier/sieve/variable-obstruction.md) shows why one fixed finite list of rational tests at the largest prime cannot settle every squarefree index. The [shared-height formula](working-notes/lucas-frontier/sieve/variable.md) lets us construct one cutoff passing the entire list, even with the old prime and angle conditions. This limits the method. Granville’s conjecture remains open here.

![One cutoff can satisfy all tests in a fixed finite list](working-notes/lucas-frontier/sieve/variable-obstruction.svg)

**Lucas sequences · Eliminating the unknown cutoff at a repeated prime**

For odd primes $p,r$, $7\le p\le5000$, $r\not\equiv\pm1\bmod p$, the [period test and finite checks](working-notes/lucas-frontier/sieve/dualproj.md) give witnesses at $p^a r^b$ and $2p^a r^b$ for every $a\ge2,b\ge1$. The other prime $r$ has no size bound. Two equations use the same unknown counts, which cancel when we sum their translates.

![Two commuting sums of shifts cancel an unknown vector](working-notes/lucas-frontier/sieve/dualproj.svg)

**Lucas sequences · Bounding the number of missing signs**

A [criterion using the factors of $q-1$](working-notes/lucas-frontier/sieve/upper.md) bounds the loss of rank of a binary sign matrix without building it. It gives full rank at $q=281474976715169$. Its hypotheses are restrictive, and the corresponding question at $q^2$ remains open.

![Bound on the rank loss and the largest observed loss by cofactor](working-notes/lucas-frontier/sieve/upper.svg)

**Lucas sequences · Filtered sums in Lean**

[Lean checks the two filtered floor sums](working-notes/lucas-frontier/sieve/filtered.md) for every periodic choice of positions. At $q=29$ the kernel checks two formulations of the finite exclusion. The larger computations and the arithmetic comparison still need formal verification.

![Filter out multiples of 3 and retain the other terms](working-notes/lucas-frontier/sieve/filtered.svg)

**Lucas sequences · A witness at products of two distinct odd primes**

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [computer-assisted proof draft](working-notes/lucas-frontier/sieve/transport.md) gives a prime appearing for the first time to odd order at each of $pq$ and $2pq$, for **all distinct odd primes** $p,q$ with $pq>15$. The primes have no upper bound. A hypothetical failure makes one prime a neighbor of a multiple of the other. This permits a finite check of 2,352 residue classes. [Lean](working-notes/lucas-frontier/sieve/ThresholdBands.lean) verifies that one new endpoint preserves every eligible floor sum at once. The [second verifier](working-notes/lucas-frontier/sieve/staged.md) counts from the other end and reproduces the exclusion.

![Mapping an interval to a larger list while preserving its tested parities](working-notes/lucas-frontier/sieve/transport.svg)

![Classes remaining at five stages of the second verification](working-notes/lucas-frontier/sieve/staged.svg)

**Lucas sequences · Three odd primes, one of them 3**

For the same coefficients, the [three-prime draft](working-notes/lucas-frontier/sieve/trifast.md) gives witnesses at $3pq$ and $6pq$ for **all primes $3<p<q$**. Skipping multiples of 3 leaves just two sums to compare. Two programs find the same two classes after 45 tests and eliminate both after 63 tests. This is a computer-assisted argument awaiting independent review.

![How two remaining residue classes disappear after refinement](working-notes/lucas-frontier/sieve/trifast.svg)

**Lucas sequences · Two primes with arbitrary positive exponents**

When at least one exponent is greater than one, the [mixed-power draft](working-notes/lucas-frontier/sieve/mixed_rigidity.md) gives witnesses at $p^a q^b$ and $2p^a q^b$ for odd primes $p<q$, $q\ge7$, under a condition on how many sign patterns are missing at $q$. A separate finite check removes this condition for $7\le q\le251$. A reflection pairs a multiplier with its inverse. It removes a restriction on the residue of $q$ when $b=1$.

![Three columns remain distinct after deleting one row](working-notes/lucas-frontier/sieve/mixed_rigidity.svg)

**Lucas sequences · How many sign patterns would have to be missing?**

The [inverse-label argument](working-notes/lucas-frontier/sieve/inverse.md) gives a necessary condition for failure in the returning-prime case. At every repeated level of the largest prime, the number of new independent constraints on possible signs would have to grow faster than linearly in that prime, by a fixed power. We still lack a matching upper bound.

![Products of prime labels isolate individual matrix entries](working-notes/lucas-frontier/sieve/inverse.svg)

**Lucas sequences · Why squarefree indices are simpler**

In the same family, [an elementary argument](working-notes/lucas-frontier/sieve/sqfree.md) at any squarefree index with at least two odd prime factors forces the largest prime to have appeared earlier if no witness exists. Further congruences restrict that possibility. [Lean](working-notes/lucas-frontier/sieve/Squarefree.lean) checks the discriminant obstruction given the residue inputs.

![At index 35 two congruences exclude both a square and a negative square](working-notes/lucas-frontier/sieve/sqfree.svg)

**Lucas sequences · When every prime repeats and the largest one can return**

Write $N=hq^e$ with every prime repeated, $q$ largest, $q\nmid h$ and $h$ divisible by an odd prime. In the same coefficient family the [divisor criterion](working-notes/lucas-frontier/sieve/joint.md) gives a witness for every prime $q$ in an explicit progression for each such $h$, at $N$ and also at $2N$ when $N$ is odd.

![Eight classes represented by divisors of a neighbor of the largest prime](working-notes/lucas-frontier/sieve/joint.svg)

[An explicit bound](working-notes/lucas-frontier/sieve/rank.md) also treats sufficiently large $e$ for each $q$, without any progression requirement. It gives a threshold beyond which no additional sign dimensions can go missing.

![The bound on missing signs for six primes](working-notes/lucas-frontier/sieve/rank.svg)

**Lucas sequences · Testing an old prime at its own powers**

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, [a proof draft](working-notes/lucas-frontier/sieve/windows.md) gives a primitive prime of odd multiplicity outside the discriminant at $N$ and, for odd $N$, also at $2N$. Here $N$ has at least two distinct odd prime factors, every prime repeats, and its largest prime $q$ is at most 100,000. All exponents can grow independently. For larger $q$ the draft gives two criteria and quantifies how many sign patterns would have to be missing for a counterexample.

![Two short intervals give a contradiction from the parity of row and column sums](working-notes/lucas-frontier/sieve/windows.svg)

**Lucas sequences · Four slopes remove the size bound**

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, the [four-slope proof draft](working-notes/lucas-frontier/sieve/crossings.md) treats $N$ with at least two odd prime factors and every prime repeated. Remove all copies of the largest prime $q$ and call the remainder $h$. If $h$ divides neither $q-1$ nor $q+1$, the draft gives a primitive prime of odd multiplicity outside the discriminant at $N$, and also at $2N$ for odd $N$. There is no size bound. [Lean](working-notes/lucas-frontier/sieve/Crossings.lean) checks the two final parity contradictions.

![Why the cutoff forces the doubled test to count both remaining units](working-notes/lucas-frontier/sieve/crossings.svg)

**Lucas sequences · When every prime repeats**

For coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$, an [earlier draft](working-notes/lucas-frontier/sieve/spectrum.md) handles mixed indices where every prime occurs at least twice. Write $S$ for the product of the distinct odd primes. This also allows a possible old prime. The bounds are $5\le S\le20000$ for odd indices and $5\le S\le5000$ for even ones. The exponents can grow independently without bound. The same argument handles some primes occurring once. [Lean](working-notes/lucas-frontier/sieve/Spectrum.lean) verifies the final algebraic identities. The general conjecture remains open.

![Doubling the slope leaves counts over whole blocks of positions](working-notes/lucas-frontier/sieve/spectrum.svg)

**Lucas sequences · A route through two sign equations**

For $Q\equiv2\bmod4$ and $P^2<4Q$ with coprime nonzero coefficients, [removing one prime](working-notes/lucas-frontier/sieve/descent.md) reduces the eventual existence of a primitive prime of odd multiplicity to two questions about prefixes of sign vectors. Both questions remain open for unbounded moduli. A [finite check](working-notes/lucas-frontier/sieve/descent.txt) through 3,000 already covers infinitely many extensions of the checked levels by a new prime. The draft gives the exact conditions and explains why a collision need not imply a Lucas exception.

![How removing a singleton and removing a repeated prime lead to different equations](working-notes/lucas-frontier/sieve/descent.svg)

**Lucas sequences · How much of a large index do we need?**

For $Q\equiv2\bmod4$ and $P^2<4Q$ with coprime nonzero $P,Q$, the [factored-index test](working-notes/lucas-frontier/sieve/compression.md) works directly on primes and binary exponents. A successful test certifies a prime away from $P^2-4Q$ that first appears at the specified index with odd multiplicity. An unsuccessful test leaves the index undecided.

![Why two levels can use the same parity](working-notes/lucas-frontier/sieve/compression.svg)

The [product theorem under review](working-notes/lucas-frontier/sieve/products.md) gives families with arbitrarily many distinct primes, squarefree products included. Choose one of nine pairs of residue classes and take any positive powers of any two or more distinct odd primes from that pair. Other examples use fixed primes and let all the exponents vary. The general conjecture remains open.

![Three possible residue sets no matter how many factors are used](working-notes/lucas-frontier/sieve/products.svg)

**Lucas sequences with complex roots · Two primes and unbounded exponents**

For $Q\equiv2\bmod4$ and $P^2<4Q$ with $P,Q$ coprime nonzero integers, a witness is a prime away from $P^2-4Q$ appearing for the first time with odd multiplicity in the Lucas term at the given index.

* [Pairing the tests](working-notes/lucas-frontier/sieve/half-step.md) gives a witness at $2^c p^a$ for **every odd prime** $p$ and $a,c\ge2$. Lean checks the [floor identities and parity obstruction](working-notes/lucas-frontier/sieve/HalfStep.lean).
* [Two odd primes](working-notes/lucas-frontier/sieve/odd-pairs.md) gives a witness at $p^a q^c$ and $2p^a q^c$ for odd primes $5\le p\le2000$ and $q\not\equiv0,\pm1\bmod p$, with $a\ge2,c\ge1$. There is no upper bound on $q$.

![A cutoff that fails the paired test](working-notes/lucas-frontier/sieve/half-step.svg)

![A third test rules out a cutoff the first two miss](working-notes/lucas-frontier/sieve/odd-pairs.svg)

Both arguments use the [same sign equation](working-notes/lucas-frontier/sieve/half-step.md#1-the-common-input-for-both-two-prime-arguments). They await independent review. The arithmetic reduction and the exhaustive searches remain outside Lean.

**[Prime powers for complex roots](working-notes/lucas-frontier/sieve/digits.md)** · [Two growing exponents](working-notes/lucas-frontier/sieve/mixed-digits.md) · [Lean checks](working-notes/lucas-frontier/sieve/Digits.lean)

For coprime $P,Q$ with $P^2<4Q$ and $Q\equiv2\bmod4$, new drafts cover both $N$ and $2N$ for every prime power $N\ge25$, as well as $N=16$. A computer-assisted argument also covers $N=3^c p^a$ for every $c\ge1$, $a\ge2$ and prime $p\ge11$. Lean checks the complete-block cancellation and the finite prime-power tables. Neither draft has been formalized end to end.

![Why only two digits of a cutoff matter](working-notes/lucas-frontier/sieve/digits.svg)

![A common block length across growing exponents](working-notes/lucas-frontier/sieve/mixed-digits.svg)

**[Complex roots and seven fractions](working-notes/lucas-frontier/sieve/seven.md)** · [Fixed multiples and verification programs](working-notes/lucas-frontier/sieve/multiples.md)

For $Q\equiv2\bmod4$ and complex roots under the stated hypotheses, a new proof draft covers $n=Mp$ for every prime $p\ge29$ and $M=1,\ldots,14,18,22,26$. Lean checks the seven-test table for $p,2p$. The arithmetic reduction and the fixed-multiple extension await review.

![Seven parity tests eliminate all 1,536 possible patterns](working-notes/lucas-frontier/sieve/seven.svg)

**[Fibonacci indices with arbitrarily many primes](working-notes/fibonacci/README.md)** · [High powers](working-notes/fibonacci/powers.pdf) · [General reduction for review](working-notes/fibonacci/bridge.pdf) · [New parity proofs in Lean](working-notes/lean/README.md)

**[Sixteen ways to make a square](working-notes/fibonacci/smooth.pdf)** · [Lean proof](working-notes/lean/FirstPrimes/FibSmooth.lean) · [Fibonacci and Lucas research updates](working-notes/fibonacci/README.md). The proof covers all Fibonacci indices whose prime factors are all at most 5.

![Four independent choices give all sixteen square products by index set](working-notes/fibonacci/blocks.svg)

**[Spatial patterns, quantum measurements and diffraction](working-notes/response/patterns.md)** · [New weighted recurrence families](working-notes/response/weighted.pdf) · [Literature review](working-notes/response/literature.md)

**[Domino tilings as a model of matter](working-notes/response/README.md)** · [Seven-page draft](working-notes/response/response.pdf) · [Lucas extensions at 21, 42, 17 and 19](working-notes/quartic/paired.pdf). Explore how a preference for one orientation changes the fluctuations in a closely packed layer.

![Three distributions on the same 13 by 20 rectangle](working-notes/response/strip.svg)

**[Working notes · Fibonacci, Pell and Lucas](working-notes/README.md)** · [Fibonacci draft](working-notes/fibonacci/Fibonacci.pdf) · [Pell extension](working-notes/pell/main.pdf) · [Lucas extension](working-notes/lucas/README.md) · [Lean proofs of selected steps](working-notes/lean/README.md) · Proposed proofs, audit notes and reproducible checks.

**[Why new primes matter · A guide to the Lucas research](working-notes/reader-guide.md)** · [Finiteness and its sharp boundaries](working-notes/smooth/README.md) · [Explicit families and proof calculations](working-notes/quartic/README.md) · [Scope of the numerical searches](working-notes/diagnostics/README.md)

[Main results](#main-results) · [Six explorations](#six-explorations) · [Run the checks](#reproduce-the-checks)

## Main results

[Flips](#1-frozen-tilings) · [Pillows](#2-aztec-pillow-polynomials) · [Ribbons](#3-staircase-ribbons) · [Darts](#4-equal-areas-in-a-dart) · [Forty](#5-forty-congruent-scalene-triangles) · [Other counts](#6-other-triangle-counts) · [Lengths](#7-many-different-side-lengths) · [Hexagons](#8-equal-areas-in-a-regular-hexagon) · [Mondrian](#9-seven-piece-mondrian-partitions) · [Dominoes](#10-domino-counting-formulas) · [Spectres](#11-polygonal-spectres) · [Rings](#12-a-first-ring-of-neighbors)

### 1. Frozen tilings

<a href="flips/frozen.svg"><img src="flips/frozen.svg" width="680" alt="Two different fillings of the same twelve-sided region with triangles and thin rhombi."></a>

Neither arrangement has a legal first move. Allowing thin rhombi at both endpoints, a twelve-sided board can have any prescribed number of isolated tilings from two upwards.

[Walkthrough](WALKTHROUGH.md#1-frozen-tilings) · [Research note](flips/README.md) · [Count the layers](flips/layers.md) · [A connected example](flips/detours.md)

### 2. Aztec pillow polynomials

<a href="guide/pillows.svg"><img src="guide/pillows.svg" width="680" alt="Five domino tilings. One has no vertical dominoes, three have two and one has four."></a>

The five pictures give $1+3t^2+t^4$ when each vertical domino contributes a factor of $t$. The proposed gcd formulas describe all common factors for two orders, assuming Ihle’s product formula.

[Walkthrough](WALKTHROUGH.md#2-aztec-pillows) · [Research note](pillows/README.md) · [Gcd theorem](pillows/gcd.md) · [1,683 comparisons](pillows/gcd_check.py)

### 3. Staircase ribbons

<a href="ribbons/contact.svg"><img src="ribbons/contact.svg" width="680" alt="A bent ribbon next to two bottom contacts with a red square marking their overlap."></a>

A ribbon made of right and up steps with at least two turns can cover the plane. The forced overlap above a finite bottom row rules out rectangles, half-strips and integer enlargements of the ribbon itself.

[Walkthrough](WALKTHROUGH.md#3-staircase-ribbons) · [Research note](ribbons/README.md) · [The quadrant case](ribbons/quadrant.md)

### 4. Equal areas in a dart

<a href="darts/seven.svg"><img src="darts/seven.svg" width="680" alt="A concave dart divided into seven equal areas in groups of one, two and four."></a>

Seven equal-area triangles fill the dart with parameter 41/26. The proposed largest reduced numerator in this particular cutting scheme is $N^2-8$ for odd $N$ from five upwards.

[Walkthrough](WALKTHROUGH.md#4-seven-triangles-in-a-dart) · [Research note](darts/README.md) · [Nested cuts](darts/growth.md)

### 5. Forty congruent scalene triangles

<a href="forty/forty-B.svg"><img src="forty/forty-B.svg" width="580" alt="A corner patch with two highlighted edges of length seven forming a straight line."></a>

The only candidate has sides 5, 7 and 8. In one of two forced boundary patterns the red seam must be filled by 7 + 7. The corner angles forbid that first 7. A second blocked seam eliminates the other pattern.

[Walkthrough](WALKTHROUGH.md#5-forty-copies-of-one-triangle) · [Research note](forty/README.md) · [Check the arithmetic](forty/verify40.py)

### 6. Other triangle counts

<a href="guide/counts.svg"><img src="guide/counts.svg" width="680" alt="Four equilateral triangles divided in two or six make eight or twenty-four congruent pieces."></a>

A grid of $m^2$ equilateral triangles produces $2m^2$ or $6m^2$ congruent scalene pieces. The proposed classification through 134 gives only these counts. Extending it through 159 uses an external exclusion at 135.

[Walkthrough](WALKTHROUGH.md#6-which-other-triangle-counts-work) · [Research note](scalene/argument.md) · [Replay ten searches](scalene/README.md)

### 7. Many different side lengths

<a href="triangles/examples/hexagon20.svg"><img src="triangles/examples/hexagon20.svg" width="465" alt="Twenty triangles with sixteen sizes. The repeated side lengths are 17, 21, 25 and 102."></a>

This hexagon contains 20 equilateral triangles with 16 sizes. Equal-size pairs point in opposite directions. The coordinates give a direct check independent of the broader classification.

[Walkthrough](WALKTHROUGH.md#7-how-many-different-sizes-fit) · [Research note](triangles/README.md) · [Coordinates](triangles/examples/hexagon20.json) · [More boards](triangles/README.md)

### 8. Equal areas in a regular hexagon

<a href="guide/hexagons.svg"><img src="guide/hexagons.svg" width="680" alt="Six equal-area pieces in each board. Repeated letters mark pieces with the same shape."></a>

The right-hand board nearly works, but the two A pieces still match. On a triangular grid the proposed catalogue has five convex layouts with five pieces and eighteen with six. All repeat a shape.

[Walkthrough](WALKTHROUGH.md#8-equal-areas-in-a-regular-hexagon) · [Research note](hexagons/README.md) · [Five pieces](hexagons/five-piece-argument.md) · [Six pieces](hexagons/six-piece-argument.md)

### 9. Seven-piece Mondrian partitions

<a href="mondrian/seven.svg"><img src="mondrian/seven.svg" width="680" alt="A 1638 by 585 rectangle cut into seven distinct integer rectangles whose areas differ by at most eight."></a>

Multiply the two side lengths printed on each piece. The largest area exceeds the smallest by just eight. With exactly seven pieces the proposed limiting best gaps are 8 for nonsquare rectangles and 280 for squares.

[Walkthrough](WALKTHROUGH.md#9-seven-rectangles-with-almost-equal-areas) · [Research note](mondrian/README.md) · [Check the bounds](mondrian/check.py)

### 10. Domino counting formulas

**[Download the offline width lookup](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/width-lookup.html)** · [199 families](dominoes/sign-classification.md) · [Download the referee packet](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/recurrence-review.zip)

Open the saved HTML file to check a width from 1 to 4,294,967,294. The proposed classification concerns Stanley’s original denominator. [How rarely the extra sign matters](dominoes/sign-density.md) and [a conditional interval for the limiting density](dominoes/sign-bound.md) address larger widths.

~~~text
4,294,967,294 widths   →   736,280,107 excluded by 7 or 30
                       →        67,073 further splits in 199 families
                       → 3,558,620,114 irreducible

At width 23          4,096 = 2,048 + 2,048
At width 215         same split pattern since 216 = 24 × 3²
~~~

The extra prime-times-square obstruction has a proposed density cost below 17.2 per 100 million. Further ordinary Pell squares could cause additional losses.

**[Read the 12-page manuscript](dominoes/manuscript.pdf)** · [Text and proof](dominoes/manuscript.md) · [Run all ten checks](dominoes/check-manuscript.py)

How long is the shortest counting rule? Can the original polynomial be split into smaller rational pieces? The [square-relation test](dominoes/label-orbits.md) addresses the second question at any one width. The [Lucas and Paley extension](dominoes/lucas-paley.md) tests a separate arithmetic obstruction and sharpens the proposed estimate for rare primes. Each argument still needs independent review.

~~~text
Board width    Terms    Distinct rates    Degrees of rational factors
      6          8             8          1 + 1 + 3 + 3
      9         32            32          32
     13        128           112          16 twice, 48, 48

Eight Lucas sequences  →  15 prime candidates  →  0 after period checks
Prime limit 2³², with every positive exponent tested by periodicity
~~~

[Research package, reading order and reproducibility guide](dominoes/README.md#initial-research-package)

**Three new research drafts.** The [Pell square investigation](dominoes/pell-result.md) studies the arithmetic behind repeated roots. The [weighted domino proof](dominoes/local-two.md) and [its extension](dominoes/local-two-more.md) propose two infinite families with full recurrence order at every width. The [forest calculation](dominoes/forest-five.md) uses a different argument at positive rational weights. Each needs independent review.

~~~text
Primitive Pell factors     3 → 4,294,967,295       only 7 and 30 give squares
Infinite families          a × p^b, a ≤ 100       same answer proposed for every b ≥ 1

Width 13 dominoes          weight 1 → 112         weight 2 → 128
Five rows of forests       rational weight > 0 → 32 terms
~~~

**Which square test is still needed?** The [new prime sieve](dominoes/paley-sieve.md) and [Paley graph argument](dominoes/paley-rank.md) address the extra square class in the domino proof. The [smaller-field estimate](dominoes/pell-radical.md) improves the bound when one prime is very large.

~~~text
For mixed m with largest prime q below 2³²
    Is L_m a square?             still a separate question
    Is q times L_m a square?     ruled out in the proposed proof, any size m

Index p²q with q very large     earlier bound on log q     new bound
If L_(p²q) is a square         order p² log p             order p²
~~~

**Which primitive Pell factors are squares?** Our [proposed classification](dominoes/pell-classification.md) gives only 7 and 30 among indices above 1. It includes [a shorter proof for every prime pair](dominoes/pell-pair-short.md). The argument uses finite proofs and still needs independent mathematical review. [Replay the shorter proof](dominoes/pell-audit.md) or [check the original version](dominoes/check-pell-classification.py).

~~~text
Split the index into a power of two and an odd part M
Odd primes in M       None       One             Two or more
M alone               1          only 7          five equations → no squares
2 × M                 none       none            period ten or local test → only 30
4 × M                 none       none            opposite positions → none
8, 16, 32, … × M      none       none            paired lifts → none
~~~

**All prime pairs, and all odd indices.** Our [new two-prime proof](dominoes/pell-bridge.md) proposes that the primitive Pell factor is nonsquare at every $p^a q^b$ for distinct primes and positive exponents. The [extension to three or more odd primes](dominoes/pell-many.md) and [prime-power argument](dominoes/README.md#2-a-nonsquare-estimate-for-every-higher-odd-prime-power) together with the pair result leave only 7 among odd indices above 1. This is a computer-assisted research draft awaiting independent review. See the [Dedekind eta argument](dominoes/pell-doubling.md) and the [overview](dominoes/pell-result.md).

~~~text
Suppose a square exists
        ↓ signs agree after multiplying a position by 8
Five equations force a repeating pattern of length 9
        ↓ the pattern collapses to zero
Signs of a doubling difference all vanish
        ↓ a modular function would have bounded denominators
Its coefficients have ever larger powers of 2 in their denominators
~~~

**Earlier bounds for two primes.** For $p<q$ and all positive $a,b$, the [proposed two-prime result](dominoes/pell-pair-powers.md) rules out squares at $p^a q^b$ when $q\le10^{90}$. When both exponents are at least two it works at every size. The [verifier](dominoes/pell-pair-powers.cpp) tests residue classes.

~~~text
Prime gap          2                4 through 230        232
Pell square        excluded         excluded             outside these earlier bounds
Method             reciprocity      congruences
~~~

**Twin primes at any size.** The [new reciprocity proof](dominoes/pell-twin-symbol.md) proposes that no positive powers of twin primes give a primitive Pell square. The earlier [midpoint calculation](dominoes/pell-twins.md) gave a lower bound of $10^{100600}$ on the smaller prime. A sign test that changes with the midpoint now reduces the question to a finite list. A [separate estimate](dominoes/lucas-gaps.md) counts possible exceptions at any prescribed even gap. The [paired trace method](dominoes/pell-next.md) treats repeated prime factors.

**Pairs at arbitrary distances.** For each prime above 3 count how many times 2 divides the one of its neighbors divisible by 4. The [new sign formula](dominoes/pell-matched.md) proposes that equal counts rule out a primitive Pell square for every pair of positive exponents.

~~~text
17 − 1 = 16 = 2⁴ × 1     same count     47 + 1 = 48 = 2⁴ × 3
17 and 47 work, as do 17 and every prime q ≠ 17 with q ≡ ±15 (mod 32).
~~~

**More prime factors.** The [eight-position test](dominoes/pell-eight.md) proposes four infinite families for odd indices and their doubles. Each line allows all positive exponents on the odd primes. A prime's level counts the factors of two in its even neighbor divisible by four. These rules and the equal-level theorem alone cover a limiting two-thirds of squarefree prime pairs. See the [calculator](dominoes/pell-eight.py) and [second implementation](dominoes/pell-eight-replay.cpp).

~~~text
Levels of distinct odd primes        Example of an odd index
a, a+2                               7 × 31
a, a+1, a+1                          3 × 7 × 23
a, a, a, a+1                         3 × 5 × 11 × 7
a, a, a, a, a                        3 × 5 × 11 × 13 × 19
~~~

**A broader two-prime rule.** The [combined sign tests](dominoes/pell-levels.md) propose nonsquareness for all positive powers of two distinct primes above 7 whose levels differ by at most ten. This explicit condition covers about 99.93% of prime pairs in the limit. See the [verifier](dominoes/pell-levels.py), [local check](dominoes/pell-levels-local.py) and [counts](dominoes/pell-levels-counts.txt).

~~~text
Prime     Neighbor          Level
17        16 = 2⁴ × 1         4   ┐
                                  ├  difference 8, covered
12289  12288 = 2¹² × 3       12   ┘
~~~

**Do two associated Pell numbers ever multiply to a square?** [Le’s 2002 summary](https://zbmath.org/6173945) reports this result. The [proposed classification](dominoes/pell-companion.md) says the two positive indices must be identical. Removing all square factors gives a different number each time. [Congruence verification](dominoes/pell-companion.py)

~~~text
Index             1   2   3    4    5    6     7     8
Associated Pell   1   3   7   17   41   99   239   577
Squarefree part   1   3   7   17   41   11   239   577
                                        ↑
                                    99 = 9 × 11
~~~

**Two prime factors, one of them 2.** The [prime-2 proof](dominoes/pell-two.md) proposes that $L_{2^a q^b}$ is never square for any odd prime $q$ and any positive exponents. It also treats a broader quotient of associated Pell numbers. See the [finite checks](dominoes/pell-two.py). A separate [internal audit](dominoes/pell-two-audit.md) includes a [standalone verifier](dominoes/pell-two-audit.cpp).

~~~text
Index 2⁴ × 3²       v = 2³ × 3 = 24        primitive factor X₇₂ / X₂₄
Index 2⁸ × 5³       v = 2⁷ × 5² = 3200     primitive factor X₁₆₀₀₀ / X₃₂₀₀
~~~

**What would settle arbitrary prime pairs?** The [sign-list reduction](dominoes/pell-symmetry.md) removes the exponents from a necessary condition for a square at any odd index. For two primes it gives a question about the symmetries of a single list. The general symmetry claim remains conjectural. [Proof check and experiments](dominoes/pell-symmetry.py)

~~~text
Candidate index 17ᵃ × 41ᵇ     Position in the list for 17
                             1  ── multiply by 41 mod 17 ──►  7
Required for a square        same sign at both positions
Actual signs                 +                                −
~~~

**Three ways to study the sign list.** A [floor formula](dominoes/pell-floors.md) uses ordinary integer divisions. A [rank bound](dominoes/pell-rank.md) shows how many independent signs of circular units would have to be missing for an extra symmetry. A [modular period formula](dominoes/pell-periods.md) computes the same signs from a weight-two modular form. These are proposed reductions. The final symmetry argument is open.

~~~text
Three examples
Counting at 17       position 7 gives five hits in a half-circle    → minus
Rank at 29           3 missing dimensions out of 14                 → too few for symmetry
Periods at 17        positions 1, 2, 7 give 0, 0, 2 modulo 4       → plus, plus, minus
~~~

**Do both signs always occur?** The [nonconstancy proof](dominoes/pell-both.md) proposes yes for every prime above 7. [Dedekind sums](dominoes/pell-dedekind.md) give an exact test for any extra symmetry, and [seven equations](dominoes/pell-three.md) exclude families of symmetries of orders three and four. The full conjecture remains open.

~~~text
Counting at 17            Positions 1 and 7 give crossing differences 0 and 2 mod 4.
Finding opposite signs    At 23 look at positions 13 and 2. At 73 use 52 and 51.
Testing symmetries        Order 3 is excluded at 31. Order 4 is excluded at 17.
~~~

**What if both shuffles repeat after three moves, up to sign?** The [two-way cubic proof](dominoes/pell-cubic.md) proposes a nonsquare for every exponent in that case. [Check the proof's residue cycle](dominoes/pell-cubic.py). Separately, the [crossing-count search](dominoes/pell-symmetry-replay.cpp) found no extra symmetry for any prime from 11 through ten million. See the [experiment](dominoes/pell-symmetry.md#4-what-was-checked).

~~~text
13³ = 36 × 61 + 1           61³ = 17,460 × 13 + 1
        ↓                             ↓
Both remainders are 1. All indices 13ᵃ × 61ᵇ with a,b ≥ 1 qualify.
~~~

**Can a power of two rule out every unwanted shuffle?** The [reciprocal-root proof](dominoes/pell-reciprocal.md) proposes a solution whenever a power of two is minus one modulo the odd part of $(q-1)/2$, where $q$ is the larger prime. [Check the estimates](dominoes/pell-reciprocal.py).

~~~text
Larger prime q       (q − 1)/2      Odd part      Power of two
41                   20             5             4 ≡ −1 mod 5
97                   48             3             2 ≡ −1 mod 3
Both examples cover every smaller odd prime and every pair of positive exponents.
~~~

**A separate symmetry problem.** Which multipliers can leave the entire sign list of a single prime unchanged? The [general question](dominoes/pell-symmetry.md#2-the-remaining-one-prime-question) remains open. The [proposed square classification](dominoes/pell-classification.md) does not depend on the following restrictions.

~~~text
Possible symmetry at one prime                What it would force
Preserves the doubling differences       →    no x + y = z among these multipliers up to sign
Preserves the sign list                  →    missing circular-unit sign dimensions
Reciprocal condition after dividing by d →    order divides 2d above an explicit cutoff
Has order three                          →    many cosets of the group generated by 8 and −1
Odd group with an additive triple        →    a similar lower bound on the coset count
~~~

[Sum-free condition](dominoes/pell-sumfree.md) · [Joint rank bound](dominoes/pell-joint.md) · [Reciprocal condition](dominoes/pell-projection.md) · [Order three](dominoes/pell-triples.md) · [Odd subgroups](dominoes/pell-edge.md)

**One more than a power of two.** The [weight rule](dominoes/pell-weights.md) proposes a nonsquare at both an odd index and its double when the distinct odd prime weights add to one more than a power of two of size at least two. For each prime, take the largest power of two dividing its square minus one and divide by eight. [Check the rule](dominoes/pell-weights.py).

~~~text
Odd primes       3    7   11   13   17
Weights          1 +  2 +  1 +  1 +  4  =  9  ✓
Exponents        any positive integers
~~~

**A filter for every index.** The [modulo-seven proof](dominoes/pell-seven.md) proposes that any further primitive Pell square must have an index divisible by 49 or by a prime that is 1 or −1 modulo 7. It allows arbitrarily many primes and every power of 2. See the [standalone verifier](dominoes/pell-seven.py).

~~~text
Index factors                  Filter result
2⁸ × 3⁵ × 5 × 7 × 11 × 17      nonsquare
7 or 2 × 3 × 5                 known squares
7² or 13 × 17                  this filter is silent
~~~

**No limit on the number of primes.** The [modulo-13 argument](dominoes/pell-thirteen.md) gives another family of nonsquares for odd indices with at least two distinct primes. Use only the classes below. The same result holds after multiplying the index by 13 once. See the [short check](dominoes/pell-thirteen.py).

~~~text
Prime residues modulo 13      Number of distinct primes
3, 4, 9, 10                   any
2, 6, 7, 11                   even

Example                       3 × 17 × 23 × 43 × 61 × 101
~~~

**Beyond Pell.** For [Lucas and Lehmer sequences](dominoes/lucas-density.md), the new draft studies how many times a prime divides the first term where it appears. The proof would give a new prime of odd multiplicity at almost every index, including in the Fibonacci and Pell sequences.

~~~text
Pell term 7     169 = 13²       new prime, even multiplicity
Pell term 13    33461 prime     new prime, odd multiplicity
~~~

**What if the neighbors are composite?** The same [proposed proof](dominoes/pell-twin-symbol.md) excludes squares in the quotient below for every even midpoint $n\ge4$. The [Lucas finiteness result](dominoes/lucas-units.md) allows a fixed set of primes and one additional prime in the index.

~~~text
Neighbors       Pell quotient                         Square?
3 and 5         P(15) / (P(3) × P(5)) = 1345          no
5 and 7         P(35) / (P(5) × P(7)) = 1800193921    no
n−1 and n+1     P(n²−1) / (P(n−1) × P(n+1))           no
~~~

**When do extra factors of two help?** The [sum-of-divisors proof](dominoes/pell-shifts.md) gives the following examples for distinct primes $p,q\ge10001$.

~~~text
Index             Condition          Proposed conclusion
4p²q              p ≥ 4q             no primitive Pell square
8p²q              p ≥ q              no primitive Pell square
~~~

**How often do repeated primes work?** Pick $t$ distinct primes up to $X$, with $t$ fixed. The [new counting argument](dominoes/lucas-corners.md) proposes at most $O_t(X^{t-0.3}\log X)$ exceptional ordered tuples, even if we test every choice of positive exponents on every nonempty subset. The [internal audit](dominoes/lucas-audit.md) gives a stronger estimate for arbitrary integers too.

~~~text
Two primes chosen once      pq     p²q     pq²     p²q²     p³q    ...
Same pair tested             ✓      ✓       ✓       ✓        ✓    ...
A single exceptional index counts against the whole pair.
~~~

**How often can the Pell test fail?** A [two-prime estimate](dominoes/pell-box.md) leads to a [proposed density-zero result for all indices](dominoes/pell-tail.md). The [consequence for dominoes](dominoes/stanley-density.md) concerns irreducibility of the original polynomial. Its exact density remains open.

~~~text
Pick a large integer n
   ├─ test L(n) alone             → failure rate tends to zero
   └─ test every divisor of n     → 7 or 30 already obstruct some widths

Proposed irreducibility density        0 < D ≤ 29/35
~~~

**Weights and factorization.** A [short argument for three factors](dominoes/three-factors.md) leaves just five identities at rational squared weights. The [irreducibility draft](dominoes/irreducibility.md) asks a different question about the same polynomial.

```text
Squared weight               1/2       1       5       other positive rationals
Three-factor identities       1        3       1                  0

Width 7     →    degree 16    →    two factors of degree 8
Width 14    →    degree 128   →    proposed irreducible
```

**Where else does this happen?** The same question about the shortest counting rule leads to [perfect mazes](dominoes/grid-trees.md), [rooted forests](dominoes/curves.md), [four ways to glue a strip](dominoes/surfaces.md) and [straight trominoes](dominoes/bars.md). The [research guide](dominoes/README.md#follow-up-investigations) separates finite checks from general drafts.

```text
Minimum number of earlier counts used by a linear recurrence

Perfect mazes, 15 rows    16,384 terms → 12,288 bases → 10,240 survive
Rooted forests, 3 rows         8 terms → 6 survive at a special weight

Dominoes, 6 rows           straight join    reversed join
  open top and bottom        19 cylinder       7 Möbius
  top joined to bottom       13 torus          6 Klein
  (even lengths only)

Straight bars, all lengths      11 rows → 786      12 rows → 783
```

<a href="dominoes/widths.svg"><img src="dominoes/widths.svg" width="680" alt="Four example widths with prime factors and tests for repeated roots."></a>

**How many earlier counts do we need?** At width 13 the [classical expansion](dominoes/stanley.md) gives 128 terms. Guo and Tao’s [Remark 5](dominoes/priority.md) already gives the cancellation leaving 112. Our [earlier recurrence calculation](dominoes/orders.md) covers every width through **999,999** and [arbitrarily large widths](dominoes/orders.md#6-an-infinite-family-with-both-sources-of-repetitions) when the width plus one has no prime factor above 19. Start at 2^ceil(width/2). Multiply by 7/8 if 14 divides the width plus one and by 3/4 if 30 does. [Run the checker](dominoes/orders.js) or [verify three examples directly](dominoes/orders.md#an-independent-check-at-three-widths).

**Could this work for every width?** Our [proposed computer-assisted proof](dominoes/all-widths.md) reduces all widths to one finite calculation. Two implementations found witnesses for all **247,726,076** required divisors. The draft would establish Guo and Tao’s Conjectures 9 and 10, including a density of 90% for widths with simple roots. The algebra and searches need external review.

**What changes if we count pairs of tilings?** The [working manuscript](dominoes/manuscript.md) proposes recurrence orders for any number of ordered tilings of the same board, and for cylinders with odd circumference. [Read the adversarial review](dominoes/audit.md) · [Run the board checks](dominoes/moments.js)

```text
Board                         Choices before merging     Distinct bases
Rectangle, width 6, one tiling         2³ =   8    →          8
Rectangle, width 6, ordered pair       3³ =  27    →         26
Cylinder, circumference 15             2⁷ = 128    →        120
```

The cylinder row uses even lengths. [Perepechko reported 120 in 2015](dominoes/priority.md). The manuscript explains this example using the same identities as the rectangles.

**What if a vertical domino counts more?** Giving each vertical domino weight x means that a tiling with v vertical dominoes contributes xᵛ. Our [weighted draft](dominoes/weights.md) proposes a periodicity theorem for every fixed positive weight. Its proof is separate from the large arithmetic sweep. The [transfer matrix draft](dominoes/spectrum.md) also asks for one recurrence that works for every choice of boundary states and treats even cylinders.

```text
Minimum recurrence order        Weight 1     Weight √5     Weight 2
Width 11, ordinary ends             64           56          64
Width 6, all boundary states        32           46          46

Even cylinder, circumference 14       upper bound 54  →  order 52
```

[Direct board and matrix checks](dominoes/extensions.js) verify the displayed numbers. [Perepechko’s upper bound](https://oeis.org/A028487) and a [52-term example](https://github.com/archmageirvine/joeis/blob/ff37c7d5ffe0e381fee394e5c6cc874cf42b21b2/src/irvine/oeis/a028/A028485.java) predate this work.

```text
Width + 1        2²⁰ × 3⁸ × 5 × 7 × 11 × 101 × 1009
                  ↓     ↓    ↓   ↓    ↓    ↓      ↓
Test only        2¹⁵ × 3⁶ × 5 × 7 × 11 ×  1  ×   1
                    Both 14 and 30 divide this number.
                    21/32 of the original order remains.
```

[What was already known](dominoes/priority.md) · [Direct reduction](dominoes/lift.md) · [Bound 317](dominoes/lift317.md) · [Bound 97](dominoes/lift97.md) · [Bound 53](dominoes/lift53.md) · [Review and replay](dominoes/audit.md) · [Lean plan](dominoes/lean-plan.md)

[Why 90% would settle every width](dominoes/inheritance.md) · A single unexpected repetition would recur on a positive fraction of all boards.

When the product of the distinct prime factors of n is at most 100,000, or they are all at most 29, the proposed test is exact. In this range, Stanley’s explicit denominator has a repeated root precisely when 14 or 30 divides n. For any fixed number of distinct primes sampled up to a growing cutoff, the [proposed all-powers theorem](dominoes/all-powers.md) gives simple roots for **almost every tuple, simultaneously for all exponents**. [See the three tests for 317 and 331](dominoes/all-powers.md#the-key-example). Counting n up to a cutoff instead, the [proposed density-one theorem](dominoes/one.md) gives simple roots for almost all n with any fixed number of distinct prime factors. [See the successive tests](dominoes/one.svg).

[Walkthrough](WALKTHROUGH.md#10-repetitions-in-domino-formulas) · [Research note](dominoes/support.md) · [Combined prime pair tests](dominoes/combined.md) · [Prime powers](dominoes/README.md) · [Tests through width 2,999](dominoes/finite.md)

### 11. Polygonal Spectres

<a href="guide/edge.svg"><img src="guide/edge.svg" width="680" alt="A unit edge becomes a bent path connecting red to blue, then two tiles fit along that path."></a>

The same bent path decorates every marked unit edge. Under restrictions on the angles and a simple oriented boundary, matching the first bend forces the entire path to agree.

[Walkthrough](WALKTHROUGH.md#11-making-a-polygonal-spectre) · [Research note](plane/spectre.md) · [Follow-up on bend angles](explorations/spectre.md)

### 12. A first ring of neighbors

<a href="guide/corona.svg"><img src="guide/corona.svg" width="680" alt="Two corners of a regular heptagon leave a gap smaller than a third corner."></a>

The angle gap explains why regular heptagons fail. The proposed proof also rules out an edge-to-edge first ring for any strictly convex polygon with at least seven sides and at most one repeated pair of lengths.

[Walkthrough](WALKTHROUGH.md#12-a-ring-around-a-polygon) · [Research note](plane/corona.md) · [The heptagon extension](explorations/heptagon.md)

## Six explorations

These [working notes](explorations/README.md) are earlier-stage investigations. Each entry identifies the remaining question or check.

### 13. The first bend

<a href="guide/bends.svg"><img src="guide/bends.svg" width="680" alt="A convex sector and a concave sector meet at a bend and together fill a full turn."></a>

The two sectors must balance around the original red corners. The proposed extension covers single bends strictly between 0° and 90° under the stated boundary conditions. One 60° case uses a finite check.

[Walkthrough](WALKTHROUGH.md#13-the-first-bend) · [Research note](explorations/spectre.md) · [Check the exceptional ratio](explorations/stars60.py)

### 14. One and two rings of heptagons

<a href="explorations/second.svg"><img src="explorations/second.svg" width="680" alt="The two-ring test reduces 615 records to six, then rules out all six by projection."></a>

How many distinct side lengths can a strictly convex heptagon have? With one complete edge-to-edge ring, at most four. The proposed proof for **two rings** lowers this to **three**. The final obstruction for four lengths is that the directed edges cannot add to zero. For two rings with three lengths, the [proposed extension](explorations/balanced.md) forces **a length used only once**. The two words marked open on the [earlier pattern sheet](explorations/three.svg) both fail the new test.

[Walkthrough](WALKTHROUGH.md#14-one-and-two-rings-of-heptagons) · [Research note](explorations/second.md) · [First-ring angle bounds](explorations/heptagon.md) · [Integer verifier](explorations/second.py)

### 15. Triangular boards and stones

<a href="guide/stones.svg"><img src="guide/stones.svg" width="680" alt="The two nine-row solutions are reflections. The highlighted stone touches the left or right end of row three."></a>

A matching between two colors determines the third if it passes a tree test. Reflection halves the count. Eventual divisibility by four remains open here.

[Walkthrough](WALKTHROUGH.md#15-triangular-boards-and-stones) · [Research note](explorations/stones.md) · [Check the small boards](explorations/stone_tree.py)

### 16. Square tilings with six to nine sizes

<a href="explorations/six-squares/comparison.svg"><img src="explorations/six-squares/comparison.svg" width="680" alt="Counts of square tilings after omitting one or two sizes from 1 through 8."></a>

Forbid a shared full side of both squares and require symmetry between any two squares of the same size. The proposed count with consecutive sizes starting at 1 is **31** for six sizes, **34** for seven, **40** for eight and [**16** for nine](explorations/nine.md). Across all 37 sets in the chart, two give unique tilings.

<a href="explorations/dimensions.svg"><img src="explorations/dimensions.svg" width="600" alt="Two strips can slide independently around a fixed strip."></a>

How many distinct sizes buy independent motion? The [proposed sharp thresholds](explorations/offsets-128.md) run from **9 sizes for two offsets** to **1,465 for 128 offsets**.

[All 16 nine-size tilings](explorations/six-squares/nine.svg) · [13 size sets that slide](explorations/cylinders.md) ([gallery](explorations/six-squares/cylinders.svg)) · [Four size sets with two offsets through side 23](explorations/companions.md) ([gallery](explorations/six-squares/levels.svg))

[Walkthrough](WALKTHROUGH.md#16-can-strips-of-squares-slide) · [Research note](explorations/survey.md) · [Eight-size atlas](explorations/six-squares/eight.svg) · [Six-size atlas](explorations/six-squares/atlas.svg) · [Seven-size atlas](explorations/six-squares/seven.svg) · [When can strips slide?](explorations/sliding.md) · [Independent offsets](explorations/dimensions.md)

### 17. Rotation-fixed benzels

<a href="guide/benzels.svg"><img src="guide/benzels.svg" width="680" alt="Two order-two solutions. A dark line joins each straight group of three hexagonal cells."></a>

Both small examples are unchanged by a 120° rotation. At order five the program counts 196,711,737,996,092,119 fixed tilings. The full count must leave remainder one on division by three. The large computation merits independent reproduction.

[Walkthrough](WALKTHROUGH.md#17-counting-by-rotation) · [Research note](explorations/benzels.md) · [Counting program](explorations/bfast.cpp)

### 18. The 160-piece triangle

<a href="guide/contacts.svg"><img src="guide/contacts.svg" width="680" alt="A length of 21 divided into three sevens above and a five and two eights below. Four dots mark split contacts."></a>

A split contact occurs where one edge meets a break on the other side of a seam. For 160 copies of the 5–7–8 triangle, the [proposed new bound](explorations/seams.md) is **at least 62 split contacts**. The argument builds on [forced patches](explorations/patches.md) ([diagram](explorations/patches.svg)) and [boundary arithmetic](explorations/fifty-nine.md). Existence remains unresolved.

[Walkthrough](WALKTHROUGH.md#18-why-160-pieces-is-harder-than-40) · [Research note](explorations/contacts.md) · [Check the inequalities](explorations/contacts.py)

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The quick checks use only the standard library. From the repository root run

```sh
python3 check.py
```

For the ten proof trees and the longer recurrence calculations, use a little-endian Linux system with Bash, gzip, g++ with C++17 and UBSan support, and at least 150 MB of free temporary storage.

```sh
python3 check.py --full
```

The full command includes the quick checks. The [three-length heptagon test](explorations/three.md#reproduce), [37-set square search](explorations/survey.md), [nine-size replay](explorations/nine.md#reproduce), [sliding strips](explorations/cylinders.md#reproduce), [distinct squares](explorations/offsets.md#reproduce) and [domino density calculations](dominoes/density.md#replay) have separate replay commands. The [large order-five benzel computation](explorations/benzels.md) runs separately. Three additional computations have separate instructions. The [map exclusions](triangles/exclusions.md) require upstream plantri 5.5. The [all-width calculation](dominoes/finite.md) needs SymPy. The optional [hexagon classification rebuild](hexagons/README.md#two-different-checks) uses SymPy 1.14.0 and runs separately with `bash hexagons/check.sh`. A manual GitHub Actions workflow runs the full command and checks that `python3 figures.py` regenerates the dart, ribbon, layer and Mondrian diagrams. Run `python3 -B guide/draw.py` to regenerate the additional walkthrough figures. After updating the illustrations, run `python3 -B guide/gallery.py` in the Git checkout to rebuild the offline HTML and ZIP. The other SVGs are illustrations. Use the exact coordinates and formulas in the notes for measurements.

Each folder can be read independently. The arithmetic checks detect errors in the stated finite tests. The reductions to those tests and the extensions to infinitely many cases require mathematical review.
