# Lean checks for first appearances of primes

**Lucas theorem proved in Lean 4.24.0 with Mathlib v4.24.0.** This package includes 149 modules covering the main theorem and supporting work on other problems. Ian Doxsee used Astra 6.3 extensively in the underlying research. ChatGPT and Codex assisted with the mathematics, code, formal proofs, tests and exposition.

**[Extensions beyond the original hypotheses](../lucas-frontier/README.md)** · [Sampling and square products](FirstPrimes/Stride.lean) · [Mixed signs](FirstPrimes/MovingLaw.lean) · [Quarter intervals](FirstPrimes/QuarterLaw.lean)

**[Arbitrary intervals](FirstPrimes/BinaryIntervals.lean)** · [Cyclic polynomial test](FirstPrimes/BinaryCyclic.lean) · [Mathematical explanation](../lucas-frontier/interval/general.md)

The 47 theorems in these two modules include the divisor criterion for finite masks, the order test for repeated differences, joint survival under a common odd-order action and polynomial divisibility for cyclic correlations. The arithmetic identifications of particular number-field signs with the cyclic vectors remain written mathematics.

**[Quarter-interval obstruction](FirstPrimes/QuarterObstruction.lean)** · [Floors and centered sums](FirstPrimes/QuarterFloor.lean) · [Periods](FirstPrimes/QuarterPeriod.lean) · [CRT](FirstPrimes/QuarterCRT.lean) · [Orbits](FirstPrimes/QuarterOrbit.lean)

At an odd squarefree composite level there is a unit multiplier giving different changes in the upper-quarter floor parity at two arguments of the same gcd. This is the finite obstruction used in [the nonsquare draft](../lucas-frontier/quadratic.md). Additional number-field and prime-power steps in that draft remain on paper.

**[QuarterTwo.no_period_all](FirstPrimes/QuarterTwoThree.lean)** rules out every period having a power congruent to 2 or its negative, for every odd squarefree composite level. [QuarterTwo](FirstPrimes/QuarterTwo.lean) proves the reduction and the case prime to three. The second file deals with multiples of three, including 15. The exceptional period 4 at 15 never reaches either target.

**[QuarterTransport.no_period](FirstPrimes/QuarterTransport.lean)** rules out a fixed multiplicative period of the upper-quarter changes whenever a power of the period is congruent to 3 or its negative modulo an odd squarefree composite level coprime to 3. The proof transfers this assumption to the previously verified sixth-interval obstruction. See [the arithmetic application](../lucas-frontier/missing.md) for remaining written steps.

## The complete proof in Lean

**[Guide to the argument](proof.md)** · [Final theorem](FirstPrimes/Unrestricted.lean) · [Scope check](CheckScope.lean) · [Kernel replay](replay.txt) · [Axioms](axioms.txt)

For coprime odd integers $P,Q$ with $P^2>4Q$, let $W_0=0$, $W_1=1$ and $W_{n+2}=P W_{n+1}-Q W_n$. At every $n\ge 13$, some prime first appears at $n$, avoids the discriminant and has odd exponent in $W_n$. The proof allows either sign of $P$ and every factorization of $n$. For Fibonacci numbers it also classifies all finite sets of distinct positive indices with square product.

The final theorem `FirstPrimes.Unrestricted.target` has type `FirstPrimes.LucasTarget.Target`. The [matrix reciprocity proof](FirstPrimes/IntegralQR.lean) establishes the [Jacobi identity](comparison.md) needed to reach this result. The [Gauss-sum paper](../fibonacci/lattice/README.md) describes a separate route. Older PDFs record earlier stages of the work.

![The conjugate changes the answer at Fibonacci index 30](../fibonacci/lattice/illustration.svg)

## Exact target and equivalent formulations

**[Statement audit](../fibonacci/target-audit/README.md)** · [Exact definition](FirstPrimes/LucasTarget.lean) · [Alternative recurrence and nonsquare test](FirstPrimes/TargetEquivalence.lean) · [Controls](FirstPrimes/TargetControls.lean)

The intended theorem is `FirstPrimes.LucasTarget.Target`. It quantifies over odd coprime coefficients with positive first coefficient and positive discriminant, and over all indices from 13 onward. The older `FirstPrimes.Lucas.Covers` quantifies over a larger coefficient class and would fail at 30. Lean proves the target with all auxiliary hypotheses discharged.

Lean verifies the equivalences with a rank test, a nonsquare test and a shortened history using only maximal proper divisors. [TargetFactors](FirstPrimes/TargetFactors.lean) proves the equivalence with the filtered last factor under the divisor-product hypothesis, which [RankFactors](FirstPrimes/RankFactors.lean) now proves. [SignAudit](FirstPrimes/SignAudit.lean) connects the signed integer equation (1) to the restricted sign tests and builds the required prime lists. It forces the exceptional bit at 5 and rules out both bits at 15 and 25. [PrimeSignAudit](FirstPrimes/PrimeSignAudit.lean) handles primes above five. [EarlyResidue](FirstPrimes/EarlyResidue.lean) checks the residue calculations on the displayed small-factor expressions. See the definitions at the end of [statements.txt](statements.txt).

**[Two general exclusions](FirstPrimes/NoReducedSigns.lean)** · [From signs to (11)](FirstPrimes/SignPeriod.lean) · [Proof of (10)](FirstPrimes/PathTen.lean) · [Two numerical examples](FirstPrimes/PeriodExamples.lean)

The sign and level assumptions of the two branches now imply the congruence (11) at every admissible endpoint. Equation (10) is proved for both paths. Both sign laws are now excluded at every level meeting the corresponding hypotheses. The proof of the sign identity appears in [Unrestricted](FirstPrimes/Unrestricted.lean).

## From interval signs to equation (8)

**[Four-page guide](../fibonacci/finite-laws.pdf)** · [Source](../fibonacci/finite-laws.md) · [Exact checks](../fibonacci/finite-laws.py) · [Statements](statements.txt) · [Axiom report](axioms.txt)

Start with **[BuildPath.adjoined and BuildPath.paired](FirstPrimes/BuildPath.lean)**. For a reduced endpoint with positive denominator divisible by $L=3k$, each theorem constructs a path and proves the appropriate congruence (8) after multiplying through by the odd number $L$. The path starts at $(1,0)$ and has positive subsequent denominators, adjacent determinant one and alternating numerator parity. The theorems use actual rational sums on the original and halved columns.

**Where the proof starts.** Both branches take the indicated level data and a restriction of the sign law (1) as assumptions. The floor sum [J](FirstPrimes/FloorBoundary.lean) uses the open interval and excludes nonunits. [Invariant](FirstPrimes/UnitOrbit.lean) and [Twist](FirstPrimes/ExceptionalOrbit.lean) quantify over odd signed arguments away from multiples of three and of the test level, and positive unit multipliers coprime to six. In the adjoined case the theorem accepts either law at $k=dq$, with $d>1$, $q$ prime at least seven and coprime to $d$. In the paired case it requires invariance at $L$, where $9$ divides $L$. The list of distinct primes is complete, and primes other than three occur to exponent one. These predicates describe the levels **after** the manuscript's reductions. Neither existence of the sign law from a putative Lucas counterexample nor those reductions are supplied by these theorems.

**How to inspect the argument**

1. [Centered](FirstPrimes/Centered.lean) and [QuadraticMoment](FirstPrimes/QuadraticMoment.lean) give an exact four-term identity at every positive odd modulus. [SquareCorrection](FirstPrimes/SquareCorrection.lean) proves divisibility by 64 of the alternating gcd-square correction. [FourTerm](FirstPrimes/FourTerm.lean) deduces divisibility by eight before halving and proves the local laws for the arithmetic sums.
2. [ResidueMoves](FirstPrimes/ResidueMoves.lean) and [NormalizePair](FirstPrimes/NormalizePair.lean) iterate the factor move with a decreasing gcd, including simultaneous changes at the two levels.
3. [IntervalSum](FirstPrimes/IntervalSum.lean), [SieveInterval](FirstPrimes/SieveInterval.lean), [FloorBoundary](FirstPrimes/FloorBoundary.lean) and [IntervalConstant](FirstPrimes/IntervalConstant.lean) prove the needed interval comparison. Subtracting the value at one avoids a separate paired-level progression calculation.
4. [ClassReduction](FirstPrimes/ClassReduction.lean), [AdjoinedClasses](FirstPrimes/AdjoinedClasses.lean) and [UnitOrbit](FirstPrimes/UnitOrbit.lean) handle gcd classes. [ExceptionalOrbit](FirstPrimes/ExceptionalOrbit.lean), [ExceptionalScale](FirstPrimes/ExceptionalScale.lean) and [ExceptionalEnd](FirstPrimes/ExceptionalEnd.lean) derive the finite-field obstruction from the twisted floor sums and eliminate the exceptional alternative.
5. [PathCancel](FirstPrimes/PathCancel.lean) cancels contributions in both orientations. [PathEight](FirstPrimes/PathEight.lean) converts this to (8) for denominator lists. [ColumnPath](FirstPrimes/ColumnPath.lean) supplies the determinant and halving calculations. [BuildPath](FirstPrimes/BuildPath.lean) constructs the path by descent and connects the results.

### From the single-level formula to the periods

Start with **[SignPeriod.adjoined and SignPeriod.paired](FirstPrimes/SignPeriod.lean)**. For any reduced endpoint with odd numerator and positive denominator divisible by $L$, these give (11) from the level and sign conditions above. [Eleven](FirstPrimes/Eleven.lean) isolates the implication using (10). The new proof supplies (10) for the entire path and its halved image.

* [GridBoundary](FirstPrimes/GridBoundary.lean) expresses the boundary contributions as sawtooth sums. If the two neighboring denominators are coprime, the triple jump occurs once. [GridLaw](FirstPrimes/GridLaw.lean) specializes all three midpoint sums and proves the required three-term reciprocity law. The third argument may have common factors with either denominator.
* [EdgeLaw](FirstPrimes/EdgeLaw.lean) uses the determinant to permute residues. [EndpointLaw](FirstPrimes/EndpointLaw.lean) retains the sum with numerator $av$ and denominator $c$ until the last column. Only at that point does the proof use $v$ dividing $C$ to replace it by the sum with numerator $a$ and denominator $C/v$.
* [PathTen](FirstPrimes/PathTen.lean) proves the telescoping identity with its endpoint correction. Its theorem `ten` gives (10) for every regular path starting at $(1,0)$ when the level divides the final denominator. It permits even levels and arbitrary numerator parity. [SignPeriod.both](FirstPrimes/SignPeriod.lean) applies this result twice.
* [WeightPath](FirstPrimes/WeightPath.lean) weights the interior corrections by inclusion–exclusion. [PeriodBridge](FirstPrimes/PeriodBridge.lean) derives (9) with a multiple of 64 as the error term, then proves (11) after multiplication by the odd level.
* [DedekindMod](FirstPrimes/DedekindMod.lean) proves the congruence for $M_n=12n s(a,n)$ at every positive modulus and odd unit numerator. [IntegerPeriod](FirstPrimes/IntegerPeriod.lean) proves the periods integral and removes the multiplier. These steps use only finite sums.
* [DedekindEval](FirstPrimes/DedekindEval.lean) proves an evaluation algorithm by Euclidean division from three-term reciprocity. [PeriodExamples](FirstPrimes/PeriodExamples.lean) uses the Lean kernel to evaluate the two periods. They equal 58,632 and −648. Both are 8 modulo 16, so the sign assumptions fail at 35 and 45, respectively. The relevant period levels are 105 and 45. The two exclusions have no sign or path hypotheses.

### A finite contradiction for both reduced branches

**[Four-page guide](../fibonacci/auxiliary.pdf)** · [Main paper, §7](../fibonacci/unrestricted.pdf) · [Theorems and types](statements.txt) · [Axiom dependencies](axioms.txt)

Start at [NoReducedSigns](FirstPrimes/NoReducedSigns.lean). The two final theorems assume only the indicated arithmetic conditions on the levels. The sign tests are their **negated conclusions**. In these statements `ps` is a list of primes, `Level` requires at least two distinct odd primes with product dividing the positive odd level, `Full` requires all its primes to occur and `Covers` rules out repeated factors away from three.

* `adjoined` rules out both `Invariant k` and `Twist k d q` for $k=dq$ prime to three, $d>1$, $q$ prime at least seven and $(d,q)=1$, with the listed level conditions at $k$ and $3k$.
* `paired` rules out `Invariant (3*k)` with $3\mid k$ and the listed level conditions at $k$ and $3k$. In the application, the old-prime term vanishes on the arguments in this test because $3\mid d$.

The main steps can be checked separately.

1. [DoubleCorr](FirstPrimes/DoubleCorr.lean), [PeriodDifference](FirstPrimes/PeriodDifference.lean) and [BinaryPeriod](FirstPrimes/BinaryPeriod.lean) compare denominators $C$ and $2C$ and derive the vanishing binary correlation. The code keeps the Jordan term as an integer multiple of 64. Repeated factors cancel by symmetric difference in [NoReducedSigns](FirstPrimes/NoReducedSigns.lean). The product 1 survives every step.
2. [PrimeInversion](FirstPrimes/PrimeInversion.lean) finds a suitable auxiliary prime and lifts the inversion exponent. [UnitPeel](FirstPrimes/UnitPeel.lean) removes the nonunits and applies [FiberCorrelation](FirstPrimes/FiberCorrelation.lean). The latter sums over sign representatives into the group algebra using the power map. A repeated Frobenius fixes the projected sum, so nilpotence forces zero even when a fiber has even size.
3. [KernelLifts](FirstPrimes/KernelLifts.lean) constructs the roots above the residues $1,\ldots,(p-1)/2$, checks projection between powers, and extends the forced relation to nonunits. [ParityObstruction](FirstPrimes/ParityObstruction.lean) verifies separation even after the modulus is divided by a small divisor.
4. [ShortShifts](FirstPrimes/ShortShifts.lean) uses $m^m$ boxes for $m$ multipliers, allowing the difference of two indices to share a factor with the modulus. [ParityIsolation](FirstPrimes/ParityIsolation.lean) applies finite differences at zero and at the negative of the smallest shift.

**Scope.** [Unrestricted.reciprocity](FirstPrimes/Unrestricted.lean) proves the [explicit Jacobi identity](comparison.md). The passage from this identity to the sign law, the level reductions and the other index cases are checked. The alternative analytic appendix is outside the formal proof and is unnecessary for these two theorems.

## From the recurrence to the local sums

Ten modules accompany the [factor move proof](../fibonacci/factor-move.pdf) and the [finite path proof](../fibonacci/finite-path.pdf). The full [statements](statements.txt) and [axiom report](axioms.txt) include these results. The numbering below follows the [standalone manuscript](../fibonacci/unrestricted.pdf).

### Section 2

* [CycloOrder](FirstPrimes/CycloOrder.lean) derives the order test using the recurrence. Given the integer divisor product `Factors`, the quotient at a proper index multiple is a Lucas term for a new recurrence. When the two new roots coincide modulo the prime, the repeated-root formula controls the quotient. This rules out an order below the prime-to-characteristic part. The theorem `outside_largest` also checks the multiplicity and first appearance for primes other than the largest odd index prime when the odd part exceeds three.
* [LinearIdeal](FirstPrimes/LinearIdeal.lean) treats a nonzero linear element $B=a+b\theta$ with coprime integer coefficients in a finite free Dedekind domain generated over the integers by $\theta$. It proves that the quotient by $(B)$ is cyclic, verifies prime ideal uniqueness and residue degree one, and transfers the two possible norm shapes to ideal factorizations. `rows` addresses the coefficients of the three linear expressions.

The [completed argument](proof.md) uses the integral power basis and proves the required norm and symbol formulas directly.

### Sections 4 and 5

**Start at the end of [LeafParity](FirstPrimes/LeafParity.lean).** Its theorems `move`, `adjoined` and `paired` prove identities about actual finite sums given arithmetic hypotheses. Here `j` is the bit from the full divisor sum, and `w` uses the extra divisor weight. The supplied list should contain each distinct prime of the level once to match the paper. Some theorems also work with shorter lists. In `move` place the prime being transferred first.

* [MobiusParity](FirstPrimes/MobiusParity.lean) takes alternating sums over a list of primes. The correction for two primes survives modulo four before halving. With more primes it disappears.
* [ReducedOrder](FirstPrimes/ReducedOrder.lean) derives the necessary affine parity from the additive order of the product of the coordinates. It shows which increments agree when a factor of three is added.
* [TripleLift](FirstPrimes/TripleLift.lean) sums the three lifts explicitly. [TransferBits](FirstPrimes/TransferBits.lean) links both transfers to actual rational sawtooth sums under a single-level parity hypothesis.
* [DirectMove](FirstPrimes/DirectMove.lean) pairs divisors to prove the factor move. The subsequent proof in [LeafParity](FirstPrimes/LeafParity.lean) discharges the parity hypothesis. It removes common factors by induction and proves the unit case by pairing opposite residues.
* [VanishingBridge](FirstPrimes/VanishingBridge.lean) connects these boundary values to the earlier [vanishing proofs](FirstPrimes/ThreeVanishing.lean). This interface takes local laws, reduction to representatives and boundary values as inputs. The proofs above now supply all three from the restricted sign assumption and the arithmetic hypotheses on the levels.

### Section 6

[FinitePath](FirstPrimes/FinitePath.lean) checks the cubic expansion, grid moments, boundary regrouping, edge subtraction and telescoping for the finite proof. The [proof above](#from-the-single-level-formula-to-the-periods) supplies the arithmetic specialization and connects the result to (11).

## Local steps in the unrestricted argument

Four modules accompany the [adversarial review](../fibonacci/adversarial/README.md). The [statement log](statements.txt) displays every assumption.

* [SawMove](FirstPrimes/SawMove.lean) defines the rational sawtooth with value zero at integers. It proves distribution over lifts, the full local sum used at 3, and the signed equality of the two half differences in (4). Here `S` is the unit sum divided by the level, in coordinates $r/p+s/L$ with $r$ nonzero and $s$ a unit. The proof needs $p$ prime and invertible modulo $L$. The direct proof above bypasses this parametrization and now verifies the parity correction (2).
* [ThreeCharacter](FirstPrimes/ThreeCharacter.lean) proves the exceptional sign law is impossible for all primes $q\ge7$ given (1) and (7) restricted to the gcd class, expressed over the field modulo $q$. It constructs the inverse of the fractional linear map and avoids at most five residues. The Chinese remainder construction and identification of the field values are in ExceptionalOrbit through ExceptionalEnd.
* [ThreeVanishing](FirstPrimes/ThreeVanishing.lean) proves the final vanishing deductions in both branches of §5. The adjoined case uses Euclidean descent from vanishing at pairs touching 3. The paired case uses symmetry and reduction to a representative $(t,1)$, reusing [Adjacent](FirstPrimes/Adjacent.lean). It also checks the shear in both orientations at an interior vertex. The local laws are hypotheses, with the bit extended by zero on nonprimitive pairs.
* [OddDegree](FirstPrimes/OddDegree.lean) proves the corrected §7 coefficient argument. Earlier even terms are allowed. Given the factorization modulo two and the first odd coefficient of the remaining factor, a rational square root cannot have bounded denominators. Deriving the factorization and identifying the coefficient for the eta product are paper steps.

[AuxiliaryThree](FirstPrimes/AuxiliaryThree.lean) checks four deductions from [§§4–5 of the standalone draft](../fibonacci/unrestricted.pdf). The theorem `cotangent_algebra` checks a field identity. The theorem `two_equations` combines two instances of the four-term relation used in (7). The theorems `symmetry` and `shear` verify the indicated consequences of vanishing and symmetry. The hypotheses are explicit in [the statements](statements.txt).

The elementary proof above bypasses the Fourier calculation. The global reciprocity input is proved in [GlobalQR](FirstPrimes/GlobalQR.lean). The finite proof avoids the analytic modular transformation. The [prime test](FirstPrimes/PrimeParity.lean) and [power series argument](FirstPrimes/Denominators.lean) cover other pieces. The [general product classification](FirstPrimes/FibProducts.lean) is applied to the proved large-index result in [Unrestricted.fibonacci](FirstPrimes/Unrestricted.lean).

## Prime parity and cancellation

The three modules below prove components of the [shorter parity arguments](../fibonacci/README.md). They do not assume the Fibonacci conjecture.

* [PrimeParity](FirstPrimes/PrimeParity.lean) proves that for every prime $p>5$ the interval floor sum is neither identically even nor the Legendre bit. The theorem `FirstPrimes.PrimeParity.witnesses` uses Mathlib's Eisenstein lemma.
* [TripleParity](FirstPrimes/TripleParity.lean) gives a single even $D$ coprime to $p$ for which the two multipliers $p+D$ and $p+3D$ give opposite parities. This is used in the [argument at multiples of nine](../fibonacci/powers.md). The theorem includes $p=5$.
* [ParityProjection](FirstPrimes/ParityProjection.lean) proves cancellation for a list of any length in a commutative monoid. The hypothesis on each outside factor is explicit. Some power of that factor must equal one of the specified translations of odd order. The single-cycle case is `FirstPrimes.ParityProjection.single`.

The identifications between the recurrence, the parity test, the group elements and the projected sum are still paper arguments. Both final witness theorems pass the axiom audit.


## A complete theorem for 5-smooth Fibonacci indices

[Read the short proof](../fibonacci/smooth.pdf) · [Inspect the statements](statements.txt)

Start at [FibSmooth](FirstPrimes/FibSmooth.lean). In the namespace `FirstPrimes.FibSmooth`, `classification` gives the exact strict exceptions 5, 6 and 12 above 2. The theorem `fibonacci` states the result from 13 on using Mathlib's `Nat.fib` and `factorization`. The theorems `square_iff` and `sixteen` classify square products and count the choices. These results require only the displayed restrictions on indices and sets. They do not depend on an unproved part of the manuscript.

* [FibSmall](FirstPrimes/FibSmall.lean), [FibThree](FirstPrimes/FibThree.lean), [FibFive](FirstPrimes/FibFive.lean) and [FibMixed](FirstPrimes/FibMixed.lean) handle the different prime supports and exponents by recurrence identities, modular arguments and inequalities.
* [FibProducts](FirstPrimes/FibProducts.lean) separates the argument for products from the first-appearance problem. Its unrestricted `sixteen` for the interval from 1 to any $N\ge12$ **assumes** the first-appearance assertion from 13 on.
* [FibSampling](FirstPrimes/FibSampling.lean) proves that an odd-multiplicity primitive prime at $rn$ stays primitive with the same multiplicity in the sampled sequence at $n>1$. It also proves the converse when every prime of $r$ divides $n$.


## Information lost by counting

[Information.lean](FirstPrimes/Information.lean) checks three finite probability calculations used in [the spatial response paper](../response/fields.pdf). The theorem `loss` expresses the difference between two sums of squares as the weighted squared deviation from the conditional mean. The theorem `exact_iff` proves equality precisely for scores constant on each observed fiber. Finally `common_change` proves that any moves connecting the same two observed levels must have the same score increment if no information is lost.

The inputs are abstract positive weights, scores and an observation on finite sets. Instantiating the moves on a rectangle, differentiating the quantum state and analyzing the Fourier response remain on paper.

## From two exclusions to infinitely many indices

For the [21 and 42 paper](../quartic/paired.pdf), the theorem `FirstPrimes.Paired.families` assumes exactly the two square exclusions displayed in [the statements](statements.txt). For each base index, the absolute value of the homogeneous factor must be neither a square nor seven times a square on the specified coprime parameters. From those premises it proves the primitive prime of odd multiplicity conclusion at $2^a3^{i+1}7^{j+1}$ for all natural $a,i,j$.

* [Transfer](FirstPrimes/Transfer.lean) proves the passage from the sampled recurrence back to the original one, with its prime support and multiplicity conditions.
* [SquareClass](FirstPrimes/SquareClass.lean) extracts an odd exponent away from the allowed prime.
* [Base](FirstPrimes/Base.lean) verifies the explicit polynomial identities and links the exclusions to both families.
* [CubicNorm](FirstPrimes/CubicNorm.lean) checks a finite obstruction modulo 5 for both signs. This is a separate step toward the exclusions.

The number field, rank bounds and local arguments proving the two exclusions are still outside Lean. The new dimer recurrences also remain on paper.

## Local uniqueness on the elliptic curves

[Lifting.lean](FirstPrimes/Lifting.lean) checks six steps from [the two papers on nine families and doubling](../nine/README.md).

* `cross` and `moved` give the rank-one algebraic obstruction to a coordinate change fixed by Frobenius. They assume the logarithmic proportionality and the indicated reduction properties.
* `curve` and `derivative` check the polynomial identities for the elliptic model and its differential after clearing denominators.
* `disk36` rules out the final congruences modulo 25. The theorem `sieve24` proves the incompatibility of the three supplied residue tables.

The checker does not construct the local logarithms, prove the rank bounds, derive the residue tables or verify the higher-dimensional argument in the [quartic paper](../quartic/README.md).

## The conditional result at 25 and 50

[Read the proof guide for 25 and 50](conductor25.md) · [Lean theorem](FirstPrimes/Conductor25.lean) · [Exact hypotheses](statements.txt)

We now have a conditional Lean proof for the two recurrence factors at all powers of five starting at 25 and twice those powers, for coprime odd coefficients with positive P and positive discriminant. Neither factor can be a square or five times a square. **One global ring assumption remains** in this result. Every ideal in the specified degree-ten ring must be generated by one element. The step from these factors to a prime appearing for the first time with odd multiplicity remains separate.

| Part of the argument | What Lean checks |
| --- | --- |
| Quotient and ideal factorization | The quotient size is exact. Under the Dedekind domain hypothesis, a square gives a square ideal and five times a square gives a specific twist of one. |
| Unit signs | Ten real embeddings realize every combination of signs on units. For an integrally closed ring, Dirichlet’s theorem bounds the number of unit square classes by 1,024. The two results force positive units to be squares. |
| Recurrence | Under the principal ideal hypothesis, both exclusions transfer to every higher power with odd coefficients. |

## A finite check with an infinite conclusion

Start at either 76 or 181 on the circle. Move one place clockwise for each factor of 3 in the index multiplier and one place back for each factor of 5. The bottom number at each stop is the value of a polynomial used to test whether a square is possible. No matter how many steps we take, that number is a nonsquare modulo 257.

![Eight possible traces and the nonsquare output at each stop](../lucas-even/cycle.svg)

In [Conic.lean](FirstPrimes/Conic.lean), the theorem `nonsquare` proves this for every pair of nonnegative exponents. It uses `V_mul` to connect the steps to the actual recurrence. The diagram gives the exact directions, while the proof needs only closure under both steps. Applying it to the integer sequence still requires the normalization in [the even-parameter note, §§4–5](../lucas-even/README.md).

## Earlier approaches and separate problems

| Source and main declarations | Checked statement | Remaining work in the manuscript |
| --- | --- | --- |
| [Denominators](FirstPrimes/Denominators.lean) · `first_term`, `cube`, `unbounded` | An integral series starting at 1 with odd first nonconstant coefficient cannot have a rational square root with a common denominator. This also holds for the cube, at any first exponent. A separate version handles any odd coefficient in odd degree. | [Pell §5](../pell/main.tex) and [Fibonacci VII §3](../fibonacci/Fibonacci.md) still need the modular construction, the boundedness input and the identification of the leading term. |
| [Adjacent](FirstPrimes/Adjacent.lean) · `vanishes` | At odd period divisible by 3, the specialized four-term identity, symmetry on units at 3, negation, doubling and the base value force the affine bit to vanish off the multiples of 3. | Derive the hypotheses from the actual divisor sums, then check the path argument in Fibonacci VII. |
| [Recurrence](FirstPrimes/Recurrence.lean) · `jump`, `U_mul`, `V_mul`, `transfer25`, `transfer50` | Sampling every mth term changes the coefficients to $V_m$ and $-(-C)^m$. The identities are valid over any commutative ring, without division. | Identify the relevant factors as cyclotomic atoms and prove the rank and valuation statements. |
| [Index25](FirstPrimes/Index25.lean) · `index25`, `index50` | In the integral polynomial quotient for the degree-ten equation, neither $P^2+C(2-\theta)$ nor $P^2+C(2+\theta)$ can be a square or $2+\theta$ times a square for odd $P$ and $4\nmid C$. | The new proof discharges this step assuming the principal ideal property. |
| [Powers](FirstPrimes/Powers.lean) · `both`, `polynomial25`, `polynomial50`, `lost_hypothesis` | The polynomial identities give the relevant recurrence factors. The two local exclusions persist under substitution at every power of five for odd coefficients. An explicit example shows the even-coefficient issue. | The number-field step now has the conditional proof above. The prime-divisor argument remains. |
| [LocalNorm](FirstPrimes/LocalNorm.lean) · `imprimitive`, `obstruction` | With the stated residue map and trace hypotheses, clearing an even denominator forces both coordinates to be even. An odd trace rules out an integral solution. | Instantiate these hypotheses at the actual completion and supply the Hilbert reciprocity argument in [the audit, §§4–5](../lucas/audit/audit.md). |
| [Conic](FirstPrimes/Conic.lean) · `orbit_all`, `nonsquare` | The modulo-257 obstruction above holds at every $3^i5^j$. | The integer normalization and the broader reduction to exceptional families remain on paper. |

The formal series proof uses descent. If a common denominator is even, the square of the cleared series is zero modulo two. A power series over the field with two elements has no nonzero element with square zero. Every coefficient is therefore even and we can halve the denominator. With an odd denominator, the first positive coefficient of the square must be even. This gives the needed contradiction without computing every binomial valuation.

## Reproduce

With [Elan](https://lean-lang.org/install/) installed, run these commands in this directory. Fetching the Mathlib cache requires internet access on first setup.

~~~sh
lake exe cache get
lake build
lake env lean CheckScope.lean
lake env lean --run Replay.lean
lake env lean Statements.lean
lake env lean Audit.lean > local-axioms.txt
diff -u axioms.txt local-axioms.txt
~~~

[Audit.lean](Audit.lean) requests axiom dependencies for 1,051 declarations. [The saved output](axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. The project uses no proof placeholders or native decision procedure. A successful build checks the precise statements in the files. It cannot certify that a manuscript supplies the hypotheses of those statements.

**Remaining issue for the original route.** The principal ideal property for this ring is still assumed in Lean. The [new reciprocity argument](../reciprocity/README.md) avoids this hypothesis for odd coefficients on paper. It has not been formalized. The paper proposes an integral basis, a discriminant computation, a Minkowski bound, and generators for the small prime ideals. None of these is supplied by a clean axiom report. See [the statements](statements.txt) to distinguish premises from conclusions.
