# Effective height inequality and the Lucas cutoff

> See the [combined transport review](transport-review.md) for the current proof boundary, revised degree and scale choices. The checked endpoint now takes only the target factorization as an input.

**Status.** Lean proves [uniform_of_atScale](FieldBudget.lean) conditional on **AtScale**. This assumption calls for integral coordinates with local estimates and a family of compatible transport matrices. It is still open. The unconditional [Granville theorem](granville-proof.md) continues to give an unspecified cutoff. Nothing here settles all indices above 30.

[Height criterion](HeightCriterion.lean) · [Transport audit](audit-transport.md) · [Arithmetic audit](audit-effective-height.md) · [Height checks](effective-replay.txt) · [Lucas checks](lucas-tail-replay.txt)

## The numerical implication

Use
$$
 s=2^{5800},\qquad b=2^{2s^{300}},\qquad \chi=2^{b^{100}},
 \qquad N=2^{2048 b^{10000}} .
$$
Given **AtScale**, every [admissible](RealContact.lean) Lucas pair and **every** $n\ge N$ satisfy [NewPrime](LucasEndpoint.lean). An odd prime outside $Q(P^2-4Q)$ divides $U_n$ exactly once and divides no earlier positive term. This is one uniform implication over an infinite interval, with a threshold far above $10^{100}$.

Here is where the margin comes from. Write $n=mk$, $h=\operatorname{ht}(\alpha/\beta)$, $H=kh$, and $a=(\alpha^k,-\zeta\beta^k,\alpha^k-\zeta\beta^k)$ with $\zeta$ of order $m$. Let $R$ be the normalized projective log radical of this triple.

1. [ExplicitSplit](ExplicitSplit.lean) puts one copy of each prime divisor strictly below $\lceil(\log n)/10^8\rceil$ into $m$. The list $L$ consists of the prime divisors of $k$ outside $m$. The proof uses the primorial bound, $t^{|L|}\le k$ for this threshold $t$, and a reciprocal sum. In particular $\log m\le10^{-6}\log n$, $\log(k/3)\ge0.99\log n$, and
$$
 \sum_{p\in L} k/p+6\le0.02k,\qquad
 2\log(2n)+(|L|+3)\log 2\le k/300.
$$
2. In the absence of a simple witness, [raw_rad](Discard.lean) and $h\ge1/3$ give $2R\le1.02H+k/300\le1.03H$. Thus $R\le0.515H$. [EffectiveLucas](EffectiveLucas.lean) checks that this is the radical of the actual balanced triple and uses the existing simple-witness implication.
3. [ExplicitScale](ExplicitScale.lean) produces the required parameters. With the construction, the height inequality gives **$R>0.802H$**. That is enough for a contradiction. The extra margin permits $\epsilon=1/100$ and $E=300$ in place of the original $10^{-4}$ and $30000$.

The [field budget](FieldBudget.lean) is also checked. For $d=[K:\mathbb Q]\le2m$ the proof gives
$$
 b^{1000}(2d)^{100}(1+h+\log H)<H/\chi^{100}.
$$
The useful estimate is $1+h+\log(kh)\le h(5+3\log n)$. It cancels the unbounded root height against the factor $h$ in $H$. The remaining comparison uses only the scale and the small part of the index. This is why there is no hidden upper limit on $P,Q$ in the budget.

## What Lean proves about height

[explicitHeight](ExplicitScale.lean) applies over any number field to a nonzero balanced additive triple. For $s\ge10^{10}$, $0<\epsilon\le1/100$, $\epsilon\log s\ge40$, $b=2^{2s^{300}}$ and $\log H\ge1000 b^{10000}$, it gives
$$
 R>(0.982-18\epsilon)H
$$
**provided** the data in [Inputs](HeightCriterion.lean) can be constructed at the indicated scales. The general statement is stronger than the Lucas application in its range of fields. The hypothesis is substantive and includes the local arithmetic. The proof chooses $q=s^3\lceil H^3\rceil$, $T=b^6\lceil H^3\rceil$. The construction is requested for all choices satisfying the scale bounds, which includes this one.

| Checked step | What it discharges |
| --- | --- |
| [ProbeDigits](ProbeDigits.lean), [ProbeSaving](ProbeSaving.lean) | Taylor coefficient estimates at finite and infinite places, loss from truncation, placewise minimum and product formula |
| [IntegralCertificates](IntegralCertificates.lean) | Exact integer lifts at arbitrarily large certificate primes, polynomial evaluation and certificates for the full family |
| [EffectiveAssembly](EffectiveAssembly.lean) | Polarization, strong packets at the chosen degree, shared first error in the stacked rank, congruences, decoding and contradiction via the [price proof](algebraic-price.py) |
| [HeightCriterion](HeightCriterion.lean) | Actual digit forms and probe matrices, dimensions, aspect ratio, costs, congruences and the composition of the preceding steps |

For example, an integer lift of a Witt solution need only satisfy $A+B=C$ modulo the prime power. Choose $u$ inverse to $A$ modulo that power. Multiplying the three blocks by $u(C-B),uA,uA$ makes the sum exact over the integers and preserves the residues. All entries are units at the chosen primes. This removes a separate prime-supply and lifting assumption from the criterion.

The local estimates give an upper bound on the target mean of
$$
 T\big((1.002-3w)H+R/2\big),\qquad w=0.498-3\epsilon .
$$
If $R\le(0.982-18\epsilon)H$ this is at most $-0.001TH$, enough for the price contradiction. The proof takes the minimum over blocks separately at each place before averaging.

## What the audit changed

The [arithmetic audit](audit-effective-height.md) checks the order calculation with repeated index primes, ramification, the norm budget, rounding and the replacement congruences. It also explores a shorter six-factor Lucas construction. That variant has separate local checks in [ReducedTail](ReducedTail.lean). The main implication above uses the grouped factors and does not rely on the six-factor estimate.

The [transport audit](audit-transport.md) found two problems with a literal implementation and a quantifier issue.

* The proposed large box exceeds the existing log-cardinality cap on a pad. Keep the small pad inside the original folding theorem and add a separate outer box for repairs. [NestedPads](NestedPads.lean) checks both directions with the matching and cost hypotheses exposed.
* Working over the full characteristic-zero field would make the reduction test vacuous. Use $\mathcal O_K[1/A_0]$ for intermediate masks and descend to integral endpoints. Only certificate primes dividing $A_0$ need to be removed in this step. The auxiliary primes can divide $A_0$.
* The same permutation must work across the labels. [CommonTurn](CommonTurn.lean) chooses it before the polynomial. The same first matrix must also work across labels, as required by [Route](EffectiveAssembly.lean).

The proposed repairs give intermediate lemmas. They have yet to be instantiated together to construct **Route**.

## Remaining proof obligations

**AtScale** takes Lucas field data, a spanning condition and the proved numerical budget. There are two coupled tasks in its conclusion.

1. Construct the actual integral target and replacement digits. They must have exact nonzero additive values, congruences modulo $\ell^s$, bounded houses, the high-power saving at every embedding and the finite weights at every finite place. [Section 3 of the draft](effective-tail.md#3-integral-factors-with-prescribed-archimedean-sizes) is a proposed construction via fractional ideals, Minkowski and lattice rounding.
2. For the same digits, construct **Route** for every sign array and strong packet family of a fixed shape. This includes common index sets, even fibers, a shared first matrix, congruent second matrices, rank leakage and cost estimates. Use the [original transport note](effective-transport.md) with the [audit corrections](audit-transport.md). The degree bounds, packet existence and final assembly are already downstream of this task.

For the first task use the following adjustments to match the Lean interface. For a positive valuation $t$, take $\lfloor(t-1)/E\rfloor$ copies in group $E$ and one in group $1+((t-1)\bmod E)$. This agrees with ordinary quotient and remainder, including multiples of $E$. The lemma **groupAt** proves the numerical weight estimate. The construction still has to realize these weights by ideals and the evaluated factors.

Use $Z=H/(b-3)$ in the digit recipe. Since $B_{ie}\le H+1$ and $H>b$, the length $\lfloor B_{ie}/Z\rfloor+3$ is at most $b$, within the upstream code limit of $b+1$. Fill unused coordinates with zero. Use the actual maximum weighted length $K$ of the three blocks in the polynomial form. It is bounded by $b+4E^2+2$. With $W_*=Z+2L_0+3$ where $L_0=100(2d)^4(1+h+\log H)$, the field budget gives ample room for $(K+2)(W_*+3)\le1.001H$ and $W_*<2H/b$. The slack in each length absorbs the factor error $U$ while retaining the full archimedean deficit divided by $E$. These are instructions for the proposed construction, outside the checked implication.

The highest priority is the second task. A useful first test is to fix one shape and the two boxes and produce the common integral matrices after localization and descent, retaining the exact bounds in **Route**. This would test the most fragile part of the proposed proof independently of the lattice construction.

## Reproduction

Use Lean 4.34.1, [openai/math at a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory), and the [Granville build](granville-proof.md#reproduction). Keep the absolute directory printed as **Local products in** by verify_granville.sh for the Lucas modules. Run the [price build](effective-transport.md#formal-checks) and retain its generated directory in the shell variable **out**. From this directory with **build** still pointing to the Lake build, set **lucas** to the local products directory and run

~~~sh
set -e
(cd "$build" && lake build +Mathlib.NumberTheory.Primorial:olean \
  +OAI.NumberTheory.ABC.Rational.ProbesDimensions:olean \
  +OAI.NumberTheory.ABC.Rational.ProbesDivisor:olean \
  +OAI.NumberTheory.ABC.Witt.Specialization:olean \
  +OAI.NumberTheory.ABC.Effective.Fold.PaddedPath:olean \
  +OAI.NumberTheory.Vojta.Unbounded.RadicalProperties:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales:olean)
export LEAN_PATH="$(cd "$build" && lake env printenv LEAN_PATH)"
sh check-effective.sh "$out" "$lucas"
~~~

The [script](check-effective.sh) also works with the first argument alone for the nine height and auxiliary modules. It recompiles the files, checks the printed axiom reports and runs kernel replay. The named endpoints use only propositional extensionality, classical choice and quotient soundness. **AtScale** is a visible argument to the theorem, so this axiom report does not establish its existence.
