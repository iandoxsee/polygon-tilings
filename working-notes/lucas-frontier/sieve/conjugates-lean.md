# What Lean checks in the four-conjugate argument

Run `bash verify_conjugates.sh` here with the repository's Lean 4.24.0 and mathlib environment in `../../lean`. If the matching compiled mathlib is already on `LEAN_PATH` and Lean is on `PATH`, use `LUCAS_PREBUILT=1 bash verify_conjugates.sh`. The [recorded output](conjugates-lean.txt) includes axiom reports and complete statements. Compiling is independent of PARI. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and formalization.

## From one factorization to the cubic

The [trace calculation](CyclotomicSquares.lean) takes a field embedding into a field containing $\zeta$ of odd period. For $\eta=\zeta+\zeta^{-1}$, every power trace $a$ satisfies $2-a=(2-\eta)r^2$ and $2+a=s^2$ in the smaller field. The proof uses symmetric geometric sums. This includes even exponents by adding the odd period.

The [algebraic calculation](FourConjugates.lean) and [combined theorem](ConjugateCover.lean) then transport a single factorization

$$P^2-2Q-sQ\eta=\delta A(2-\eta)^e w^2$$

by four field maps, with $P,Q,s,\delta$ integers, $s^2=1$, $sQ\ne0$ and $e$ any natural number. The twist $A$ is arbitrary. At $T=s(P^2/Q-2)$ the four conjugates yield a square on the quartic and an explicit point on the cubic of the [49 proof](forty-nine.md). The theorem requires that the images be power traces and that $T$ avoid the pole. Separate theorems verify distinct roots for distinct conjugates and nonzero twist product, the reverse implication for nonzero scaling, and the center $-c$ for the linear twists $1+c\eta$, $c=\pm1$. [Tests](ConjugateChecks.lean) include the failure of the reverse implication at a pole under Lean's totalized division.

## Two local tests

[LogSaturation](LogSaturation.lean) proves the linear algebra over an arbitrary discrete valuation ring. Independent reduced columns lift to independent columns over its fraction field. If the number of columns meets an upper bound on the dimension of the global space, every integral vector in that space reduces into their residue span. Consequently a new independent tangent excludes a second point at a known center. A tangent and center logarithm together independent modulo that span exclude the entire other disc. The rank bound, the local expansions giving the secant and affine congruences, and the concrete residue matrices are inputs.

[DyadicHalf](DyadicHalf.lean) checks an additional identity for a Frobenius lift $F$. Write $F(x)-x^2=2x^2d_x$ for integral digits and let bars denote reduction to characteristic two. At $l-l^2=b$ one has

$$\overline{d_l}=\bar b+(1-\bar l)^2\overline{d_b},\qquad
\overline{d_{1-l}}=\bar b+\bar l^2\overline{d_b}.$$

For nonunits the displayed quotient itself can fail to be integral. The [even-valuation extension](NonunitHalf.lean) checks the identity after stripping powers of four from each of $l$ and $1-l$. It also checks multiplicativity of the digit in additive notation and its vanishing on units congruent to one modulo four. This convention normalizes the Frobenius difference, so the digit need not equal the exponent-based digit in other notes.

These are reusable parts of the proof. The passage from a missing witness to the initial factorization, the descent rank certificates and the analytic elliptic logarithm calculations still require separate verification.
