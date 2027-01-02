# Quarter signs and primitive divisors of odd multiplicity

[Research report](parallel.md) · [Check log](parallel-checks.txt) · [Lucas frontier](../README.md)

## A uniform simple-prime theorem with a smaller height bound

[Theorem and proof guide](scale38.md) · [Lean endpoint](Scale38.lean) · [Exact size comparisons](DoubleLog38.lean) · [Checks](scale38-checks.txt)

For every admissible integer Lucas pair, every $n$ with $\log\log n\ge 10^{1032}+77$ has an odd primitive prime divisor of multiplicity one. The digit count of the new cutoff has 1,032 decimal digits, down from 29,882. The proof combines a triangular count, a sharper radical estimate and a smaller transport construction. Whether every $n>30$ has an odd-multiplicity witness remains open.

## A smaller uniform cutoff

[Proof and estimates](scale37.md) · [Lean endpoint](Scale37.lean) · [Integer comparisons](Tower37.lean) · [Checks](scale37-checks.txt)

Write $T(x)=\lceil\exp(\exp(\exp x))\rceil$. Every admissible Lucas pair has a new odd prime of multiplicity one at every index $n\ge T(68805)$. The previous uniform cutoff was at least $T(1200009)$. The largest gain comes from a sharper auxiliary polynomial count for the three coordinate systems. The full claim for all $n>30$ remains open here.

## Ordinary prime-index squares when three divides the coefficient

[Benchmark](benchmark36.md) · [Descent and logarithm proof](proof36.md) · [Independent verifier](audit36.py) · [Lean recurrence](Benchmark36.lean) · [Lean direction tests](Directions36.lean) · [Checks](benchmark36-checks.txt)

For the question $U_p(P,Q)=m^2$ with $3\mid Q$ we obtained a general rank criterion. At 31 it excludes an entire punctured residue disc by a computer-assisted argument. At 41 the known directions give a hyperplane of dimension eight, and the rank ceiling is nine. All local tests of the indicated type at two are exhausted. This separates a successful application from the precise missing global input. **The uniform benchmark remains open.**

## Which tests can exclude a single exception?

[Research audit](reset35.md) · [Six simultaneous balances](balance35.md) · [Global test at three](disk35.md) · [Checks](reset35-checks.txt) · [Replay](check-reset35.sh)

For any finite list of indices, infinitely many common pairs pass the six balance conditions and prescribed finite local square tests while each index has a primitive prime of multiplicity one. One integer per index can also satisfy the applicable sign congruences up to the precision in the construction and approximate the true root with vanishing relative error. Improving fixed constants in the balance inequality cannot suffice. The alternative test on the exact curve needs a global bound on rational divisor classes. Known points already defeat its simplest form at 42. **The unrestricted theorem above 30 remains open.**

## Excluding a single square

[Root rounding](repeat34.md) · [All corrections](support34.md) · [Six simultaneous restrictions](free34.md) · [Primitive-prime obstruction](degree34.md) · [Adaptive Jacobi test and audit](audit34.md) · [Checks](isolate34-checks.txt) · [Replay script](check-isolate34.sh)

For an admissible integer Lucas pair let $F_n=\Phi_n(\alpha,\beta)$ be the signed last layer and $g=\gcd(n,F_n)$. At $n>30$ a counterexample is precisely a square $|F_n|/g$. We obtained new individual exclusions. **The unrestricted theorem above 30 is still open.**

* For $n=tr$ with every prime of $r$ dividing $t\ge3$, set $D=\max(6,\varphi(t)/2)$. If $r\ge1024D(32|Q|^2+1)^2$, the positive ordinary equation $F_n=m^2$ is impossible for **every** $P$. The proof splits $|Q|$ into two coprime integers, proves they equal the two root magnitudes, then uses that forced assignment to exclude the integer roots. For all signs and corrections a separate application of Bérczes–Evertse–Győry gives a much larger bound depending only on $t$ and the prime support of $Q$.
* At indices with at least three odd prime divisors and correction one, a single square forces **six** expressions in the coefficients to contain many distinct primes at sufficiently large height. This uses no second point in the same square class. The bound is exponential in the number of odd index primes at the larger threshold.
* A primitive prime in a suitable positive-density set forces an odd witness even if the prime itself appears twice. The set can be chosen using the real sign pattern at every index, or independently of that pattern for all sufficiently large indices. We have no proof that the prime divisors of every actual term must meet the set.
* A finite menu of polynomial Jacobi tests positive on the whole real ray can be defeated. Allowing a sign change gives a new test and an explicit two-coefficient progression for each index. The modulus can be large.

These results are paper proofs. Four Lean modules verify selected reductions, including the conversion of sign masses to integer root sizes and the last divisibility contradiction. The auxiliary polynomials, analytic estimates, number-field arguments and quoted height theorem remain outside Lean. The repeated-factor results do not cover general squarefree indices. See the [minimal-index reduction](effective-granville.md) for why this matters.

## Using all conjugates of the exact square equation

[Integer test](probe33.md) · [Degree bound](margin33.md) · [All signs](signs33.md) · [Angular recovery](angle33.md) · [Independent audit](audit33.md) · [Check log](square33-checks.txt) · [Replay script](check-square33.sh)

The goal remains open for general integer Lucas pairs. The exact obstruction is that the [primitive part](audit27.md) $T$ could be a square. The results below apply across index factorizations.

* **Testing an individual pair.** An auxiliary Lucas factor and a Jacobi symbol can certify an odd primitive valuation without factoring the target. The first 32 probes found a witness in all 82,280 tests and the first 13 sufficed on 89 deliberately misleading examples. Any fixed finite menu can still be defeated.
* **Counting possible exceptions.** Each hypothetical failure gives $d=\varphi(n)/2$ simultaneous square equations in the real cyclotomic field, up to one of finitely many bounded factors. In $|P|\le2H, |Q|\le H^2$ the new effective count has height exponent $4/2^d\le1/16$ up to logarithms for every $n>30$. Its dependence on $n$ is large. The proof also gives congruences excluding individual pairs.
* **Comparing two points.** Above an explicit height, two different ratios in the same square class require many split primes in their cross product difference. For $d\ge16$ one threshold requires $98d-1$ such primes. This does not exclude a first point in an arbitrary class.
* **Recovering the coefficients.** The uniform sufficient index for unique reconstruction of a hypothetical square drops from $10^{17}$ to $30031$. Real roots already have recovery for every $n>30$. For nonreal roots the remaining small-modulus possibility requires $31\le n\le30030$ and $Q\ge2981$. Large square moduli remain possible in the argument.

These are paper arguments with exact calculations. Lean checks selected reductions in [Margin33](Margin33.lean), [Angle33](Angle33.lean), [Signs33](Signs33.lean) and [Budget33](Budget33.lean). In particular the number-field reciprocity identity, character estimates, auxiliary polynomials, determinant method and logarithmic estimates have not been formalized.

## Real-root recovery at every index above 30

[Main theorem in Lean](AllReal32.lean) · [Proof and audit](audit32.md) · [Two primitive primes](support32.md) · [Simultaneous obstruction](four32.md) · [Determinant bounds](joint32.md) · [Angular theorem](geometry32.md) · [Real parameters](lehmer32.md) · [Checks](joint32-checks.txt)

For every admissible integer pair with real roots and every $n>30$, a square primitive part would already determine the coefficient ratio uniquely from its square root and the corresponding residue within the candidate's height. Lean checks this implication end to end, including the finite cases. Under the quadratic splitting condition at least two distinct primitive primes must occur throughout this range, by the paper argument and exact product checks.

Simultaneous squareness can be ruled out in new coefficient ranges. For example, at even $d=\varphi(n)/2$ with $Q=q^2$, odd $n$, $P>2q>0$ and correction one, it forces $q\ge P^{13/18}/K$ outside an explicit finite list of ratios, with an absolute but large $K$. This uses four sign choices for two square roots. A separate determinant argument bounds the number of pairs satisfying the simultaneous square conditions. Neither excludes every individual pair.

For nonreal roots the angular length still allowed by the sign test is at most $n^{-1/2+o(1)}$, improving $n^{-1/3+o(1)}$. The argument also extends to real parameters with rational $P^2/Q$ using normalized integer Lehmer numbers. The general odd-multiplicity rule remains open.

## Shrinking angular intervals and splitting the primitive part

[Angular proof](geometry31.md) · [Prime separation](blocks31.md) · [Independent audit and counts](audit31.md) · [Check log](blocks-checks.txt) · [Replay](check-blocks.sh)

For each sufficiently large index, every potential nonreal failure lies in a computable set of angular intervals of total length at most $n^{-1/3+o(1)}$. This includes all coefficient rows and corrections. Counting close pairs gives a vanishing fraction of possible failures in boxes $|P|\le2H,\ 1\le Q\le H^2$ when $H\ge n^{2/9+\delta}$ for any fixed $\delta>0$. For every real pair the single reconstruction bound now holds from index 90, down from 10,000. Under a quadratic character condition, at least two distinct primitive primes are forced at $n\ge2048$ for real roots and $n\ge10^{17}$ for either root type. These paper estimates avoid ABC. Lean checks the algebraic and counting reductions under their stated hypotheses. The surviving intervals can still contain integer pairs and the distinct primes can still have even multiplicities. The universal rule above 30 remains open.

## A test after the square lift

[Main proof](signed-lift.md) · [Both coefficients in Lean](Projective30.lean) · [Outside witnesses](External30.lean) · [Angular ranges](geometry30.md) · [Independent audit](audit30.md) · [Check log](signed-lift-checks.txt)

A recovered ratio can pass the lift at every marked prime and still have an odd witness elsewhere. The next digit must fit one of at most four shared square classes. An incompatible digit forces an outside witness even when all marked multiplicities are even. A separate paper argument removes the correction test for the previous angular ranges and adds coefficient cases. The universal claim above 30 remains open.

## Exact divisibility and the last surviving class

[Summary and proof](local-depth.md) · [Coefficient recovery](half-depth.md) · [Exact lift](lift29.md) · [Angular exclusion](geometry29.md) · [Cofactor](margin29.md) · [Lean checks](every-prime-checks.txt)

One coefficient progression can prescribe the multiplicity of every primitive prime on an arbitrary finite list at every index above 12. A separate size argument shows that in a hypothetical failure at sufficiently large index, the square root of the primitive part already gives enough precision for unique recovery of the coefficient ratio at its height. The paper sign argument excludes an unbounded range of coefficients uniformly in the factorization of the index. The general claim above 30 is open.

## What the positive margin proves without an ABC cutoff

[Main proof](pressure.md) · [Threshold-free inequality](Pressure28.lean) · [Exact divisibility](height28.md) · [Spacing between failures](audit28.md) · [Independent audit](margin-audit28.md) · [Replay](pressure-checks.txt)

The new bound on inherited factors has an error of order $\sqrt n$ in the logarithm. Every failure above 30 must satisfy a quantitative inequality at its actual height. Lean certificates also show exactly where numerical tests lose information. The earlier finite box now covers even failures of multiplicity **exactly one**. Emptiness for the odd-multiplicity rule remains open.

## A finite reduction for every index above 30

[Theorem and proof](finite-box.md) · [All indices in Lean](AllIndices.lean) · [Independent audit](audit27.md) · [Sharper tail](height27.md) · [Rank criteria](geometry27.md)

Every possible counterexample now lies in an explicitly bounded range of **all three variables** $n,P,Q$. Outside one coefficient rectangle, every admissible pair satisfies the rule simultaneously at every $n>30$. Inside it, the universal claim reduces to an exact finite calculation using one gcd and square test on the last layer. The calculation is too large to run. Emptiness remains open.

## One shared class across several primes

[Paired residue proof](shared-residues.md) · [Unbounded prime additions](shared-extension.md) · [679 and 903](shared-stress.md) · [Lean reductions](SharedResidues.lean)

At $7\cdot29\cdot43$ a genuine cubic obstruction survives the class test. Its projected Lucas value must be zero because the two local observations require different conjugates of the same fixed class. For a specified infinite family with arbitrarily many added primes a calculation on spaces of dimension at most five controls a related norm. Separately, the full norm to any fixed old real cyclotomic field is square at hypothetical failures for a relative-density-one set of squarefree multiples. These are necessary conditions on failures. They do not extend the continuous census or settle all components.

## Adding primes and the two stress tests

[Exact class obstruction](ray-criterion.md) · [Uniform collision rule](geometry25.md) · [Paper proof for 679 and 903](paired-core.md) · [All 970 indices](index-census.md) · [Lean descent](OddCore.lean)

The class test reduces to an odd-degree field. Old characters have an exact rule for reuse. Two primes splitting completely in the same active cyclic field force a nonzero obstruction. The paired calculation works at 679 and 903 despite the earlier rank failures. The all-coefficient drafts now cover 31 through 1,000. The general assertion above 30 remains open.

## What the genus test misses and how to compare more orbits

[The known points at 42](plane-test.md) · [Descent through the 2-part](inertia-reduction.md) · [Lean](InertiaReduction.lean) · [Local audit](audit-inertia.txt) · [Updated census](index-census.md)

At 42 the proposed plane is present unconditionally. A second arithmetic argument reduces missing comparisons to smaller fields. Together with new choices in the older two-orbit test, the draft recovers 17 composite supports. That step left two gaps through 1,000 at 679 and 903. Both fail every odd subgroup choice under the full projected rank hypothesis.

## A second differential and the last two prime gaps through 1,000

[Geometric argument](genus-anchor.md) · [Degree-five and degree-seven comparison](period-bridge.md) · [Lean](Anchor.lean) · [Updated census](index-census.md)

For squarefree indices with two distinct odd prime factors, even first coefficient and correction one, failure forces a specified plane in the reduction of the saturated space of global logarithms. On a different curve the same second coordinate gives a missing obstruction at 827. The new computer-assisted paper arguments cover every index with odd prime support exactly 827 or exactly 941. The geometry and number-field calculations need review.

## Scalability review

[Coverage, rank failures and a sufficient condition allowing isolated losses](scale-review.md) · [Support counts](audit-scale-supports.txt) · [Sign tests](audit-scale-signs.txt) · [Lean](IsolatedLoss.lean)

The five-center terminal density estimate applies in a range containing only $X^{o(1)}$ supports up to $X$, even allowing all exponent lifts. Local injectivity and nonzero terminal data can coexist with insufficient real sign rank. The more restricted family $(1,2,c,4c)$ passed all 10,566 tested odd-center sign checks in a full-rank prime sample. The review explains which arithmetic hypotheses remain.

## A fourth uniform center and an exact local test at both odd centers

[Odd-center sign tests](minus-one.md) · [Local criterion for every odd conductor](local-quartet.md) · [Sign audit](audit-minus-one.txt) · [Local audit](audit-local-quartet.txt) · [Lean sign certificates](MinusOne.lean) · [Lean local identities](LocalQuartet.lean)

For primes $p=24n+17>30$ with doubling order $(p-1)/4$ up to sign, the quartet $2,3,4,6$ synchronizes at $-1$ through every halving. The final test at that center succeeds for $p\equiv65\bmod72$. At $+1$ another fixed quartet leaves a single possible nonzero correction. The paper explains the remaining global rank and alignment conditions.

For any odd $N>30$ both odd centers retain every local torsion correction in the two digits on every distinct quartet $1,2,c,4c$. Across all five centers the fraction of labels that can lose a correction is at most $11/f$, where $f$ is the doubling order up to sign. This combines with the preceding terminal density theorem, leaving the real sign restriction and global arithmetic to be addressed.

## Two fixed sign tests and a separate density theorem

[Uniform synchronization](two-probes.md) · [Lean certificates](TwoProbes.lean) · [All five terminal tests](finite-density.md) · [One conic per twist basis element](twist-rank.md) · [Height amplification limit](height-bypass.md)

For prime $p=24n+17>30$ with doubling order $(p-1)/4$ up to sign, the same two unit pairs distinguish all discrepancies on the quartet $1,2,7,11$ at infinity and the even centers, through any number of halvings. This includes the zero norm operator. The paper gives separate explicit conditions for the final obstruction and for the Lucas application. The [next construction](minus-one.md) addresses the two odd centers.

In a different range, where the doubling order $f$ is small and $N\ge 2^{(1/2+\delta)f}$, almost every doubling orbit supplies nonzero first terminal vectors at all five centers on all but at most three gaps. Proving the required arithmetic and synchronization for even one suitable edge per center remains open. These two results cannot simply be combined since the order hypotheses differ.

## Uniform bounds for the height and for composite quartets

[Effective cutoff in Lean](price-review.md) · [Density theorem](composite-density.md) · [Descent over an unknown quadratic extension](uniform-projection.md) · [Limits of local square tests](direct-review.md) · [OpenAI and Anthropic sources](uniform-sources.md)

The strong tail now uses the smallest internal scale allowed by our current height setup. The cutoff is still astronomical. The [new Lean proof](PriceReview.lean) gives the updated coefficient window and reduction above 30.

For odd squarefree conductor with a growing number of prime factors, almost all labels in a fixed quartet family avoid collisions and have a nonzero first terminal vector at infinity. Under a bound on the subgroup index they simultaneously supply both real observations for global division. The paper argument still needs starting arithmetic and the stronger sign test for synchronization. The new [Lean checks](composite-density-checks.txt) cover selected counting, fixed-field and mask steps.

## Using both terminal coordinates

[Two-step theorem](two-step.md) · [Index census](index-census.md) · [Offline map](index-map.html) · [Projected classes](projected-star.md) · [Composite rank](composite-graph.md) · [Lean checks](two-step-checks.txt) · [Kernel replay](two-step-kernel.txt)

With two fixed anchors, an accepted quartet on $c,4c$ now controls the middle label $2c$ as well. For even doubling order at least ten, a prescribed schedule with one test per two spectators suffices if the arithmetic and sign hypotheses hold and the paired rank is positive. Universal success of the sign tests remains open.

The [census](index-census.csv) counts 970 of 970 indices from 31 through 1,000 using the all-coefficient paper arguments. The [cubic norm](cubic-transfer.md) and [projected orbit calculation](index-census.md#the-extra-calculation-at-937) recover three stops in the ordinary quartet test. The [new comparison](genus-anchor.md) recovers two more, and the [composite results](inertia-reduction.md) recover 17. The [paired tests](paired-core.md) recover the final two.

## Joining sign tests to force a terminal obstruction

[Graph theorem](sign-graph.md) · [Deficient unit ranks](unit-defect-progress.md) · [Composite pairs](composite-pairs.md) · [Graph audit](audit-sign-graph.txt) · [Lean checks](sign-graph-checks.txt) · [Kernel replay](sign-graph-kernel.txt)

Fix two labels and join two others when their quartet passes the synchronization test. If the paired terminal rank is $s$ and the graph has $b$ components beyond one per orbit, the accepted quartets carry at least $s-b$ independent terminal obstructions. The graph can omit every original doubling pair. A period bound preserves the rank estimate even with missing unit digits.

The paper applications include prime cases with three missing digits and the indices $2^a3^b q^c$ for $q=1601,1889$, $a,b\ge0$, $c\ge1$. The two new Lean modules verify selected implications. The full Lucas argument is on paper. A uniform bound on the graph components remains open.

## Synchronization when the norm operator is zero

[Real signs and paired traces](zero-window.md) · [Direct audit](audit-zero-signs.txt) · [Independent computation](audit-window-dual.txt) · [Lean checks](zero-checks.txt) · [Kernel replay](zero-kernel.txt)

A real sign test on one Kummer coordinate can force agreement through arbitrarily many halvings even when the norm operator vanishes. At 1601 and 1889 it works at all five centers on the labels $1,2,4,8$. The paper argument gives the odd-multiplicity rule for all admissible coefficients at $2^a p^b$ for these primes, $a\ge0$, $b\ge1$.

Under full circular digit rank and local degree at least nine, the paired quartets carry at least $r-1$ independent terminal vectors for $r$ places above two. It remains to prove that a quartet with nonzero vector passes the sign test in general. The induction, selected algebraic steps and finite tables have Lean checks. The number field and elliptic curve arguments remain on paper.

## Many places and composite supports

[Operator and graph argument](many-norm.md) · [Arithmetic criteria and applications](relative-norm.md) · [Direct audit](audit-orbit-norm.txt) · [Independent check](audit-relative-norm.txt) · [Lean checks](many-checks.txt) · [Kernel replay](many-kernel.txt)

The synchronization argument now works for a variable number of places above two under explicit rank conditions. Two tests on edge colours can replace searching through individual quartets at sufficiently large conductors. At composite conductor a real sign argument handles the surviving totally negative class, and a relative trace calculation treats the even centers.

A separate direct calculation gives a proposed result for all admissible coefficients at $2^a3^b q^c$ with $q=353,641$, $a,b\ge0$ and $c\ge1$. Two implementations check the composite examples. There is no general rank theorem yet. In some fields the entire norm operator vanishes. The global argument remains a paper proof with partial Lean verification.

## Synchronization through arbitrary depth

[One-orbit theorem](recursive-norm.md) · [Two-place norm argument](two-place-norm.md) · [Limit of the shared radicals](radical-recursion.md) · [Independent torsion audit](quartet-torsion.md) · [Lean checks](recursive-checks.txt) · [Kernel replay](recursive-kernel.txt)

For primes $p>2^{43}$ congruent to $65\bmod96$ with doubling order $(p-1)/4$ up to sign and full circular digit rank, the new paper argument gives a witness for every admissible pair at every $2^a p^b$ with $a\ge0,b\ge1$. A smaller-prime criterion replaces the character sum and orbit parity argument by one explicit quartet per center. Infinitude of qualifying primes is open.

On one doubling orbit a common square root aligns the first halves. At later steps the local norm equations force agreement up to a common torsion correction on selected quartets. At the last step even unequal corrections cannot absorb the trace for every such quartet. The connected geometric tower alone allows independent choices starting at the fourth division. Lean checks the abstract iteration and several algebraic reductions. The full arithmetic proof remains on paper.

## Shared signs and a uniform last obstruction

[Joint equations](joint-radical.md) · [Terminal trace theorem](terminal-trace.md) · [Algebraic first halves](shared-halves.md) · [Three-curve audit](shared-mask.md) · [Class-group relaxation](orbit-ambiguity.md) · [Lean checks](joint-radical-checks.txt) · [Kernel replay](joint-radical-kernel.txt)

Three results separate the beginning, end and remaining gap of the descent.

* One generator square root controls an entire cyclic family. A binary system imposes the unit reciprocity tests on every even cycle of sums. At the first halving, different curves share the same root signs, including the torsion choices. At 307 three individual real comparisons suffice, and in one row any two are consistent.
* At any prime $p\ge17$ with two or more places above two, the final trace test must detect some quartet when the span of root differences has dimension greater than $(p-1)/4$. Full circular digit rank implies this at all five centers. At infinity the test vectors span the entire even-weight space unconditionally. For depth three this gives a direct contradiction after alignment under the stated class hypotheses.
* First-level comparisons alone cannot exclude the common deep branch. At greater depth we still have to keep enough quartets aligned through subsequent halvings. Nor are the starting class conditions or the alignment rank proved uniformly.

A [quadratic tower argument](orbit-ambiguity.md) also permits missing unit digits and an orbit group which moves primes over the index. At conductor 201 the old projected ranks fall short by two, yet the paired comparison has rank 88 of 88 at every center. The proposed application covers $2^a3^b67^c$ with $a\ge0$ and $b,c\ge1$ for all admissible coefficients. The geometry, global arithmetic and numerical applications are paper proofs with partial Lean verification.

## One local calculation for two odd orbits

[Root formula and proof](closed-orbit.md) · [Geometric audit](automatic-samples.md) · [Split primes](split-orbit.md) · [Composite theorem](composite-orbit.md) · [Lean checks](closed-checks.txt) · [Kernel replay](closed-kernel.txt)

The new local theorem gives an exact test for halving a formal point and the possible signs to test globally. For two odd orbits of any size it uses two equations $x^2+x=a$ and linear algebra. It also identifies the exact loss of dimension when there are several local halves. The proof works in arbitrary genus arising in this construction. The [joint branch constraint](closed-orbit.md#5-a-global-restriction-on-branches-shared-by-different-curves) lets different curves constrain the same unknowns.

| Earlier requirement | New result |
|---|---|
| Find enough lifted sample points | Direct calculation from the roots modulo four |
| Put the orbit subgroup inside the group generated by doubling | Allow any odd subgroup with the required global inputs and sign tests |
| Check every tuple of local branches | Test membership in a binary linear image |
| Prime conductor in the two-orbit descent | A projected unit test at odd squarefree conductors detects both the relevant class group and the action at index primes |

[The calculation](closed-orbit.txt) agrees with the earlier 25 deep checks and covers 15 split and 40 composite cases. These are tests of the method. The proposed composite applications cover arbitrary positive exponents on the odd primes of each of eight supports and any power of two. The [relative class-number criterion](composite-orbit.md#the-class-number-condition-alone-suffices) implies the decomposition condition automatically. The class-number criterion can fail, the odd subgroup may be too small, and uniform nonvanishing remains open. None of these arguments establishes every index above 30.

The [audit of the second digit](automatic-samples.md) corrects a one-bit underestimate in the earlier proof at $m=l=3$. The even central binomial coefficient supplies the missing bit. The earlier conclusions are unchanged. The proofs use geometry and class field theory on paper. Four Lean modules check selected steps. Run [check-closed.sh](check-closed.sh) after the previous orbit build.

## Closing the five gaps in the prime families through 499

[Two-orbit proof draft](orbit-descent.md) · [Cubic witnesses](cubic-witness.md) · [Independent arithmetic replay](orbit-arithmetic.md) · [Lean checks](orbit-checks.txt) · [Kernel replay](orbit-kernel.txt)

The [earlier four-conjugate descent](../sieve/half.md) stopped at five primes with even ordinary class number. The proposed replacement uses two odd orbits of branch points. Taking pairwise ratios removes the square classes fixed by the subgroup, so we can recover the necessary signs even when the full test fails.

| Scope | Earlier | This round |
|---|---:|---:|
| Prime bases covered from 17 through 499, including all $2^a p^b$ with $a\ge0,b\ge1$ | 84 of 89 | **89 of 89** |
| Bases unresolved by these arguments | 163, 277, 349, 397, 491 | **None in this interval** |

The new five rows cover all admissible coefficients with no height bound. Two implementations agree on all 25 curve calculations. These are computer-assisted paper arguments with partial Lean verification. The geometric and class field inputs need further review. The interval describes the prime bases of the families, not consecutive coverage of every index.

Three further approaches address growth of the index and height.

* [Composite conductors](composite-lift.md) removes the equal-parity assumption at index primes in the dyadic criterion, using relative Fourier inversion when there is a correction.
* [A common denominator](shared-denominator.md) raises the necessary rank at a failure for odd $Q$ from $p^{0.08}$ to $p^{0.11}$ in the same large-index window.
* [Short multiplicative cosets](orbit-scale.md) replace a rank bound by a condition on the largest exponent in one coset. For instance if $p=3\cdot4^j+1$ is prime with $j\ge8$, the proof covers all the above powers for admissible $P^2\le|Q|$ and $Q=\pm2^c$, $c\ge3$.

The universal assertion for all indices above 30 remains open.

## Testing a single prime without auxiliary primes

[Rank bound and census](minus-rank.md) · [Dyadic proof](dyadic-lift.md) · [Improved height bounds](sparse-welch.md) · [Remaining parity](trace-screen.md) · [Alternative local check](absolute-block.md) · [Lean reports](minus-checks.txt) · [Kernel replay](minus-kernel.txt)

The [direct test](dyadic-lift.md#7-sharper-tests-for-growing-rank) uses the product of a square root with its Frobenius translate. The rank needed for the test is bounded by the valuation of an explicit resultant depending only on $p$. For example, if $4\mid Q$, put $t=v(p)+2$. Then $p-1>12t\lfloor\log_2(2(P^2+4|Q|)^t)\rfloor$ suffices at **both $p$ and $2p$**. There is also a criterion for odd $Q$. A uniform bound on the growth of the required rank is still missing.

The separate [moment proof](sparse-welch.md) uses the same prime products as before. With the [single-unit calculation](trace-screen.md), its new ranges cover every admissible $P$ with $0<|Q|\le2^b$ at both indices, including either correction and all parities. Here is the change in the exponent $b$. The previous exponents were subject to the earlier row restrictions.

| Prime | 73 | 89 | 127 | 257 | 337 | 1009 | 1021 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Previous |672|621|290|31|19|7|7|
| New |719|663|326|57|74|52|10|

These are paper results with partial Lean verification. The universal claim at every index above 30 remains open.

## Uniform overlap as the index and coefficients grow

[Main proof draft](uniform-overlap.md) · [Prime supply](large-divisor-supply.md) · [Sign correlation](welch-gap.md) · [Missing signatures](projected-collapse.md) · [Lean reports](overlap-checks.txt) · [Kernel replay](overlap-kernel.txt)

For prime and twice-prime indices with bounded narrow class group 2-rank, the new sufficient log-product is $7\log |Q|+O((\log p)^{19})$ under the stated size and parity hypotheses. It covers all admissible $P$, including both correction cases. The argument uses only short lists of conjugates. The [supply estimate](uniform-overlap.md#6-what-can-be-proved-about-the-supply-of-tests) does not settle whether the same primes have small rank. This is a criterion for individual inputs. The claim for every index above 30 remains open.

The alternative [four-factor argument](welch-gap.md) removes the earlier correction exception in the four numerical examples. The [projection test](projected-collapse.md) still works in some fields where the circular units do not realize all sign patterns. The global arithmetic and analytic estimates remain outside Lean.

## From local tests to individual contradictions

[Main proof draft and bounds](individual-collapse.md) · [Square-class dimension](local-dimension.md) · [Numerical checks](audit-collapse.txt) · [Lean reports](individual-checks.txt) · [Kernel replay](individual-kernel.txt)

A missing witness forces a product of auxiliary primes to divide a specific nonzero integer in $P,Q$. This combines with the integer gap to exclude ordinary-square failures uniformly in $P$ for explicit ranges of $Q$. A separate transfer needs just one auxiliary prime for all powers. For instance at $(P,Q)=(1,8)$ it gives every $2^a127^b$ for $a\ge0,b\ge1$. The [hypotheses and limits](individual-collapse.md#1-two-concrete-conclusions) matter. The global number-field argument remains on paper and the general claim above 30 is open.

Three complementary drafts give a [necessary factorization at six coefficient choices](pade-split.md), an [extension to even degree](even-centers.md) and a [joint sign test at two triangles](two-triangles.md).

## Ordinary squares in surviving progressions

[Main argument](moving-window.md) · [Criterion in Lean](MovingFace.lean) · [Finite test obstruction](FiniteBlind.lean) · [Audit](audit-window.txt) · [Lean reports](window-checks.txt) · [Kernel replay](window-kernel.txt)

At indices $mq$ with a varying prime $q$, any fixed list of local tests of the ordinary square leaves a whole progression untouched. The [paper proof](moving-window.md#1-statement) shows that new tests certify a proportion tending to one of the prime inputs in **every fixed reduced progression**, simultaneously for slowly growing multipliers and coefficient pairs. The estimates still allow individual exceptions. **The universal claim above 30 remains open.**

In parallel, [returning primes](cross-return.md) gives a Lean proof for all powers under a broadened residue test. [Four conjugates](quartet-infinity.md) treats $4\mid Q$ under explicit hypotheses on the odd prime, and [coefficient gaps](centered-gap.md) treats $P^2$ near $Q,2Q,3Q,4Q$. The last two are paper arguments with independent computational checks.

## Two tests for all powers of a moving prime

[Combined theorem](neighbor-axis.md) · [Lean](FivePowers.lean) · [Return density](return-density.md) · [Exact rank](exact-route.md) · [Conjugate descent](conjugate-route.md) · [Height gap](height-gap.md)

Take a prime $r$ of first index $H$, with some prime at least five dividing $H$. For any prime $q\equiv1\bmod 2\operatorname{rad}(H)$ that is a nonsquare modulo both 5 and $r$, Lean proves a witness at **every $Hq^a$ for $a\ge1$**. This applies to both signs of the discriminant and all coefficient parities. The [research note](neighbor-axis.md#scope-and-next-priorities) distinguishes this result from the paper arguments and lists the remaining gaps.

## Squarefree indices

**[One signed square test and two infinite families](squarefree-frontier.md).** [Lean](OneSquare.lean) proves the exact test for every squarefree index above 12 and every admissible coefficient pair. [TripleTower](TripleTower.lean) proves the odd-multiplicity rule at $3p^e$ and $6p^e$ for odd $P$, $Q\equiv5,7\pmod8$ and primes $p\equiv5,7\pmod{12}$. [ManyPrimes](ManyPrimes.lean) handles full and odd primorials for even $Q$ not divisible by eight. The [previous results by coefficient class](squarefree-frontier.md#which-squarefree-results-were-already-in-the-repository) include a proof draft for every squarefree index above 30 when $Q\equiv2\pmod4$ and the discriminant is negative. The unrestricted question remains open.

## Granville's eventual question

**[Explicit uniform cutoff and the reduction above 30](effective-granville.md).** [EffectiveGranville](EffectiveGranville.lean) proves the last factorization needed by the [transport argument](transport-review.md). [ExceptionWindow](ExceptionWindow.lean) sharpens the cutoff and bounds the coefficients of possible failures on an interval below it. [AboveThirty](AboveThirty.lean) reduces the full odd-multiplicity question to squarefree indices and 28 further indices below the cutoff. **The claim for every index above 30 remains open.** [Build and replay log](above-checks.txt)

### Earlier qualitative theorem

[Proof and reproduction](granville-proof.md) · [Lean endpoints](GranvilleProof.lean) · [Check log](granville-checks.txt) · [Independent audit](audit-varying-field.md)

For coprime nonzero integers $P,Q$ with nontorsion root ratio, **one common threshold works for every sequence**. At each index from that threshold onward some odd prime away from $Q(P^2-4Q)$ divides the term exactly once and divides no earlier positive term. This implies the requested odd multiplicity. Over all triples $(P,Q,n)$ with $n>30$, the set of failures of the stronger rule is finite.

The Lean proof uses the three-term case of [OpenAI's varying-field height theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean). A single root of unity suffices for existence. Two choices of base field give separate bounds on indices and coefficients. **The cutoff at 30 remains open.** This earlier proof supplies neither numerical values of the constants nor a list of possible exceptions.

The [scope check](GranvilleScope.lean) addresses a subtlety in the original wording. For non-periodic sequences one must exclude zero discriminant. The sequence $U_n=n$ is non-periodic and has no primitive primes under the discriminant rule. The theorem `section_seven` gives the precise equivalence for non-periodic sequences.

The earlier [product asymptotic](varying-field-abc.md) is a stronger paper argument that requires counting over all primitive roots. The [alternative height estimate](finite-bridge.md) and the approaches below remain useful for pursuing explicit bounds. These results were developed with OpenAI Codex and would benefit from independent mathematical review.

## Toward the cutoff at 30

[One-constant proof and verification](one-constant.md) · [Sharp paper estimates](explicit-cost.md) · [Exact exceptional-set tests](exception-audit.md) · [New descent cases](twist-exclusion.md)

[Lean now bounds](OneConstant.lean) both failing indices and coefficients in terms of a single height constant fixed independently of the index. A sharper paper argument and exact checks give specific sufficient numerical targets. The upstream height theorem leaves those values unknown. The [alternative estimate](one-constant.md#allowing-a-twelfth-power-of-the-base-degree) permits even a twelfth power of the base degree.

The independent square-class argument extends the proposed all-coefficient range through 678, subject to the earlier descent drafts and review of the new proof. [Four cubic fields](bridge651.md) resolve the loss of four ranks at 651. That calculation stopped at 679. See the [combined reduction](one-constant.md#the-remaining-supports) for the remaining inputs.

## Scope of the linear cutoff

[Prime case](linear.md) · [Every squarefree odd part](squarefree-linear.md) · [Repeated primes](linear-orbits.md) · [Mixed indices](linear-mixed.md) · [Lehmer extension](lehmer-joint.md) · [Return tests](rank-divisors.md) · [Run log](linear-checks.txt)

**Research drafts for review.** For the real-root families in [the joint bound](joint-bound.md), keep its order $b=2^aN$, parameter $D_0$, and $D=D_0/\gcd(D_0,N)$. Write $c_*=1$ for the two odd-coefficient types in the trace calculation and $c_*=2$ for type 2. For $b>30$ and $D_0>30$ the proposed necessary bound at failure is $b\le c_*(D_0+1)$. At $N>1$ we can replace $D_0$ on the right by $D$ in the covered cases.

| Scope | Conclusion and source |
|---|---|
| $D_0$ prime, every order | [Sharp for the original tests](linear.md), including the endpoint. A test surviving at the endpoint does not imply a failed Lucas witness. |
| $D$ prime or $N=1$ | [Same proof](linear.md), allowing composite $D_0$. The older $D=1$ exclusion applies for $N>1$. |
| $N$ squarefree, every $D$ | [Additional units](squarefree-linear.md) give the linear bound for actual failures. |
| $N=q^a$, $a\ge2$ | [Three and five](linear-three.md) and [the orbit argument](linear-orbits.md) cover $q=3,5$ and $q\equiv3\bmod4$ with $(q-1)/2$ a prime power. |
| $N=q^a m$ with $m$ squarefree and $q\nmid m$ | For those same $q$, [a divisor restriction](linear-mixed.md) holds, giving the sharp bound with extra conditions on $m$. |
| Other mixed orders | The [almost-linear bound](joint-bound.md) and [finite table](joint-audit.md) remain available. A general sharp proof is missing. |

For example, for every prime $p>30$, odd $u$, coprime coefficients and $P^2>4Q$, the drafts give every $n>p+1$ at $Q=4pu^2$, and every $n>2(p+1)$ at $Q=8pu^2$. These deductions use no universal-range draft. The [Lehmer argument](lehmer-joint.md) extends the joint calculation to arbitrary positive $A,A-4t$ with $(A,t)=1$ and $v_2(t)=2,3$. It gives **two different witnesses at every sufficiently large odd index** of a real Lucas sequence with $Q=v^2$, $v_2(v)=2,3$.

For real roots with even $P$ and odd $Q$, [a common reciprocal expression](quarter-pairing.md) explains the local test and the vanishing multiplier for some coefficients. General nonvanishing remains open. For nonreal roots, the [new rank-divisor test](rank-divisors.md) uses both split and inert primes, with a stronger fourth-power obstruction in the split case. It leaves exceptional returns and untwisted squares open.

[LinearGap](LinearGap.lean) verifies the last contradiction given the Fourier and Ramanujan inputs. [QuarterPairing](QuarterPairing.lean) verifies the algebra behind the reciprocal expression. The global number theory and group-algebra arguments are paper proofs. The [orbit checks](check_orbits.py), [mixed tests](check_mixed_linear.py), [exact Lehmer terms](audit_lehmer_tails.py) and [integer return audit](audit_rank_divisors.py) exercise different parts of the reductions. Rebuild with `sh verify_linear.sh` in this directory using Lean 4.24.0 and Python 3.10 or newer.

## Consecutive tails and returns

[Joint bound](joint-bound.md) · [Cutoffs and audit](joint-audit.md) · [Return primes](return-next.md) · [Fourth powers](deterministic-next.md) · [Runs](runs-next.md) · [Verification log](joint-checks.txt)

The [earlier Lean project](https://github.com/iandoxsee/lucas-primitive-divisors/blob/0d142e6cf3626fc67875929f382d84b9d30c654e/FirstPrimes/Primitive/CheckSigned.lean) and [signed cutoffs](../sieve/signed-cutoffs.md) already give eventual consecutive coverage for real roots with $v_2(Q)=2,3$ of either sign and positive squares with $v_2(Q)=4,6$. The following extensions are **paper drafts for review**.

* **Every index beyond a bound.** Combining the odd part and the power of two in the [split argument](../sieve/split-four.md) reduces the exponent in the proposed cutoff from $3+\epsilon$ to $1+\epsilon$ in the odd squarefree parameter $D_0$. Its definition changes for negative $Q$ and for squares. Two computations agree on all 492 rows through $D_0=1211$. For example the draft gives every $n>30$ when $Q=88u^2$ with $u$ odd, $\gcd(P,Q)=1$ and $P^2>4Q$, independently of the [31–606 draft](../sieve/matched.md).
* **Most returning primes.** Extending [smooth periods](smooth-periods.md) to the prime divisors of $q\pm1$ treats both root types and every return exponent at once, except for a thin set of primes that could still be infinite.
* **Individual returning primes.** A refinement of [quartic return](../sieve/quartic-return.md) uses the prime divisors of an earlier Lucas term. The examples certify every positive exponent for two nonreal sequences at specific split primes.
* **Long finite runs.** The [all-supports estimate](../sieve/all-supports.md) with a revised gap argument gives density one of successful starts for lengths $o((\log X)^{1/220})$. This allows gaps arbitrarily far out.

[JointBound](JointBound.lean) checks the abstract interpolation argument. [ReturnLift](ReturnLift.lean) checks lifting and the witness criterion under sampled rank hypotheses. The arithmetic connecting these lemmas to the bounds, the analytic estimates and the fourth-power argument remain outside Lean. Run `sh verify_joint.sh` with Lean 4.24.0, Python 3.10 or later and g++ with C++17 and the undefined-behavior sanitizer.

## A single possible twist and simultaneous exponent tests

[Integer proof and audit](single-twist.md) · [Moving tests in arbitrary intervals](smooth-periods.md) · [Lean theorem](LucasTwist.lean) · [Infinite applications](BothSigns.lean) · [Check log](twist-checks.txt)

**Kernel checked.** For every coprime pair and $n>12$ the product of $|U_{n/d}|$ over squarefree divisors $d$ of $n$ gives an exact criterion. A failure occurs precisely when the product is square or becomes square after multiplying by one possible index prime. The possible prime is determined by $n$ alone. The proof includes the lifting, repeated-root and rank arguments. For instance $(3,2+771k)$ has a witness at every $3^a11^b$ for all $k\ge0$ and $a,b\ge1$.

**Paper result for review.** For a fixed nonreal sequence, fixed power of two and a fixed number of at least two moving odd primes, one finite batch can certify arbitrarily close to full prime-tuple density for **every exponent vector simultaneously**. The draft also gives a power saving for exceptional tuples in intervals whose positions are unrestricted, and some real cases. The local comparison is kernel checked. The analytic estimates are paper arguments. Both general problems remain open.

Run `sh verify_twist.sh` here with Lean 4.24.0 and Python 3.10 or newer.

## Unbounded proofs and the obstruction at fixed orders

[End-to-end pair proof](mersenne-pair.md) · [Exact difference order](difference-order.md) · [Mixed moduli](mixed-orders.md) · [Reproduction log](deterministic-checks.txt)

* **Granville.** The main gap is still unrestricted mixed indices for a fixed sequence. At orders $2^h3^b$ we identify exactly which products of prime shifts vanish. A single exceptional prime can now be retained even when both separate folded tests miss it. The paper supplies rows for typical pairs, and two explicit progressions use just 23 auxiliary primes. A prime equal to 1 modulo every order in a finite collection defeats that collection.
* **The cutoff at 30.** The [general Lean criterion](layer-primitive.md) reduces the witness question to the nonsquareness of one integer for arbitrary coefficients. It proves the failure at 30 for $(1,2)$ and verifies three indices above it. [MersennePair.tower](MersennePair.lean) gives a direct proof with arbitrarily large coefficients, index primes and exponents. Uniform nonsquareness above 30 is still open.
* **Earlier steps now checked.** See the [diagonal and twist argument](pair-diagonal-lean.md), [rank bounds and sparse rows](reachable-lean.md), and the half-turn lemma in [DifferenceOrder](DifferenceOrder.lean). The arithmetic supply theorem and the project's Return draft remain paper arguments.

Run `sh verify_deterministic.sh` here with Lean 4.24.0 and Python 3.10 or newer. This builds eight Lean files with Std and runs both new Python checkers.

## Deterministic tests for fixed sequences

[Research report and correction on prime squares](detection.md) · [One infinite set for all sequences](universal-set.md) · [Arbitrary numbers of prime factors](antipodal.md) · [Adding a prime](add-prime.md) · [Pairs](pair-detect.md) · [Optimal rows](reachable.md) · [Prime-power signatures](square-sign.md)

Earlier drafts already give every sufficiently large prime square for each fixed sequence. The new work treats mixed indices, constructs congruence classes with unrestricted exponents, and explains which conclusions need the earlier counting theorem.

## Four approaches to the general case

[Results and reduction checks](general-audit.md) · [Two moving primes and a multiplier](unified.md) · [Rational slopes](combined-lines.md) · [Moving the conductor](moving.md) · [Targeted tests](targeted.md) · [Both coefficients varying](line-doubling.md)

For each fixed sequence the latest draft handles many simultaneous choices of $mpq$ with both primes growing, outside a power-saving exceptional set of starting primes. It also gives a limit on how many independent split tests a fixed sequence can supply at a growing prime-power order. Both general questions remain open.

## Combining local square tests

[Finite words](local-words.md) gives one certificate for every index above 30 made from a chosen set of primes. [The supply argument](local-supply.md) allows relative prime density arbitrarily close to one and any prescribed finite list, for almost every eligible coefficient pair. [An explicit progression](prime-pool.md) has a common set of relative prime density 99.5824%. These are densities of primes, and the integers generated by each of these particular sets have density zero. [Small examples](local-word-checks.txt) · [Full progression](prime-pool-checks.txt).

[Unlimited exponents](support-box.md) also removes the earlier exponent restrictions up to a polynomial bound on the product of the distinct index primes. This counts exceptional coefficients along a line and relies on the project's height estimates.

## Two ways to go beyond one large factor

[Composite orders](rough-order.md) gives a sign test at almost every prime level for lists drawn from a large set of smaller primes. The assertion for any **prescribed** list at almost every prime level assumes GRH. [Checks](rough-checks.txt).

[The coefficient sieve](box-sieve.md) fixes either coefficient and varies the other. Outside a set of density zero it treats **every index from 31 through a growing bound**, for either sign of the discriminant. It also treats unrestricted exponents on growing sets of primes using the project's height estimate. The proof applies even where the quarter-sign test misses. [Checks](box-checks.txt).

## Arbitrary prime lists

[One common order](common-order.md) proves a single sign criterion for lists of any length. For a positive proportion of possible largest primes $p$, all smaller index primes and every missing prime up to $p^{1/3}$ are allowed. [The counting argument](common-order-count.md) gives simultaneous results for growing coefficient boxes at almost every starting index and explains why the universal cutoff at 30 requires a complementary argument. [Check log](common-order-checks.txt).

## Coefficient census beyond the original box

[Negating one powered root](signed-stride.md) gives a family with witnesses at every index from 2 for all strides from 4. The [Lean proof](SignedStride.lean) checks the exact transfer. This adds 26 signed pairs to the draft-inclusive census, bringing it to **1,507,704 of 2,433,528**. [The coefficient profile](coefficient-profile.md) proves two different growth rates for the size of the prime lists and explains the conditional limit of five sixths.

## Guide

| Question | Start here |
|---|---|
| How do several missing primes enter one calculation? | [Five ratios](five-ratios.md) and [cyclic recurrences](arbitrary.md) |
| Which supports work simultaneously for many sets of missing primes? | [Density argument](simultaneous-density.md) and [deleting primes of any size](robust.md) |
| How do the sign tests give Lucas witnesses? | [Negative Q](low-turns.md), [Jacobi differences](jacobi-dyadic.md) and [second splitting](audit-transfer.md) |
| Which cases are settled in the drafts for 3 and 5? | [Three](q3.md), [its audit](audit-q3.md), [five](q5.md), [its audit](audit-q5.md) and [the affine certificate](affine5.md) |
| What is known for 7 and 15? | [Seven](leaf7.md), [fifteen](q15.md) and [the isolated pole](leaf15.md) |
| What supports the projective calculations? | [Semiprime reflection](semiprime-proof.md), [distribution](distribution.md) and [character quotients](rank.md) |

[Scaling](scaling.md) records the earlier reduction and census assumptions. The [report](parallel.md) gives the projection before signed strides. The sample counts are separate from the eventual theorems.

## Reproduction

Run from this directory with Python 3.10 or newer, with assertions enabled. The sixteen scripts below use the standard library. The first two projection tests count different ranges of primes. The direct floor checks include every residual two-prime case in the recurrence table.

~~~sh
python3 check_simultaneous_density.py
python3 check_arbitrary.py
python3 check_five_ratios.py
python3 check_leaf7.py
python3 check_leaf15.py
python3 check_low_turns.py
python3 check_jacobi_dyadic.py
python3 reach_census.py
python3 audit_parallel.py
python3 check_common_order.py
python3 check_rough.py
python3 check_box_sieve.py
python3 check_local_words.py
python3 check_prime_pool.py
python3 coefficient_profile.py
python3 check_signed_stride.py  # uses ../census/census.py
~~~

The [15 guide](q15.md#reproduction-and-limits) gives the separate C++17 and GMP instructions for prime deletion. The [earlier check log](checks.txt) includes additional numerical checks. The four earlier Lean files verify selected implications only, with their hypotheses explicit. Run them using Lean 4.24.0 and Std.

~~~sh
lean -DwarningAsError=true QuarterThree.lean
lean -DwarningAsError=true Eleven.lean
lean -DwarningAsError=true QuarterFive.lean
lean -DwarningAsError=true SignedStride.lean
~~~

The finite checks exercise the algebra, exact small cases and supporting computations. The general number theory, analytic estimates and the full Lucas conclusions require mathematical review.
