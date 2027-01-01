# Quarter signs and primitive divisors of odd multiplicity

[Research report](parallel.md) · [Check log](parallel-checks.txt) · [Lucas frontier](../README.md)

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

The independent square-class argument extends the proposed all-coefficient range through 678, subject to the earlier descent drafts and review of the new proof. [Four cubic fields](bridge651.md) resolve the loss of four ranks at 651. The next gap in this calculation is 679. See the [combined reduction](one-constant.md#the-remaining-supports) for the remaining inputs.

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
