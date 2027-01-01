# Simultaneous transport and the remaining Lucas factorization

**Lean now constructs the simultaneous transport.** The conditional endpoint is [Granville.uniform_of_target](TargetFactors.lean). It takes one explicit arithmetic hypothesis, **TargetConstruction**. This remains an open proof obligation. The unconditional [Granville theorem](granville-proof.md) still has an unspecified cutoff.

[Construction checks](construction-checks.txt) · [Transport replay](route-kernel.txt) · [Numerical replay](price-kernel.txt) · [Minkowski replay](ideal-kernel.txt)

## What the implication says

Put $s=2^{5800}$, $b=2^{2s^{300}}$, and $N=2^{2048b^{10000}}$. For every admissible pair and every $n\ge N$, **TargetConstruction** implies that an odd prime outside $Q(P^2-4Q)$ divides $U_n$ exactly once and divides no earlier positive term.

The [previous reduction](effective-review.md) left both the digit data and the matrix construction in **AtScale**. The new endpoint takes no replacement labels, matrices, interpolation polynomials, packet assumptions or free cost estimates as input. The remaining hypothesis asks for bounded integral factors of the three original entries. It is a uniform existence statement over the Lucas fields and scales, hence substantial. This work does not certify a numerical cutoff unconditionally or settle all $n>30$.

## What changed in the proof

| Lean result | What it supplies |
| --- | --- |
| [AxisLucas](AxisLucas.lean), [AxisScale](AxisScale.lean) | A common algebraic shift and additive integral encoding for all labels, with explicit bounds from the Lucas spanning family |
| [SimultaneousTurn](SimultaneousTurn.lean) | One matrix for the forward Hermite shift, color permutation and return, chosen before the polynomial |
| [FamilySweep](FamilySweep.lean) | Descent from a localization with the same matrix, then preservation of congruence under composition |
| [PaletteAudit](PaletteAudit.lean), [FoldedTurn](FoldedTurn.lean) | Two-way insertion into the nested boxes and translation with the same left factor at each node |
| [BuildRoute](BuildRoute.lean), [IntegralNetwork](IntegralNetwork.lean), [WideGrid](WideGrid.lean) | The common first matrix, the integral expansions, large repairs and channel matrices |
| [PanelSize](PanelSize.lean), [PanelLeak](PanelLeak.lean), [TransportBudget](TransportBudget.lean) | Dimension, rank loss and height prices |
| [PriceBounds](PriceBounds.lean), [CloseTransport](CloseTransport.lean) | The joint degree and height bound, then **routesOfCheap** |
| [FactorLengths](FactorLengths.lean), [FactorInputs](FactorInputs.lean) | The target code and digits, rounding, exact nonzero replacements and all labels |
| [TargetFactors](TargetFactors.lean) | Explicit choices of the remaining prices, digit bounds and base, then the implication all the way to **NewPrime** |
| [WeightedIdeal](WeightedIdeal.lean) | A separate quantitative Minkowski lemma for the remaining factorization problem |

The two cost issues are worth distinguishing. First, the [independent audit](audit-route.md) found that the public palette estimate consumes too much of the far box. The sharper bound adds $7D^2b^2$ to the logarithmic coefficient bound. Second, the [actual encoder](axis-interpolation.md) uses degree $D=s^2d+s+1$, with $d$ the field degree. If $L=s^9(2d)^8(1+h+\log d)$ is its shift overhead, bounding $L$ alone misses a factor of $D$ in the Hermite cost. Lean proves both $D\le X^{20}$ and $DL\le H/C^{70}$.

Here $X^{1000}=H$ and **the new separation parameter is $C=\exp(b^{20})$**. The large repair box lies between $H/C^3$ and $2H/C^3$. The replacement price is $TH/C$, and the replacement coordinate log bound is $H/C^{60}$. The target uses log base $1.0001H/b$ before rounding and log coordinate bound $1.0002H/b$. These choices supersede the earlier draft. The older $\chi=2^{b^{100}}$ is retained in the already proved [field budget](FieldBudget.lean).

## The exact open problem

Write $n=mk$, $h=\operatorname{ht}(\alpha/\beta)$, $H=kh$ and $a=(\alpha^k,-\zeta\beta^k,\alpha^k-\zeta\beta^k)$. There are $E=300$ exponent groups. In [LocalFactors](TargetFactors.lean) the positive integer clearing multiplier is called **D**. We denote it by $D_0$ below to distinguish it from the interpolation degree.

* Find $f_{ie}\in\mathcal O_K$ with $\prod_e f_{ie}^e=D_0a_i$ for all three entries. Require $\log D_0\le U\le H/C^{67}$.
* Choose nonnegative sizes $B_{ie}$ with $\sum_e eB_{ie}\le H+1$. Every log conjugate of $f_{ie}$ must be at most $B_{ie}+U$. The last group must additionally save $(H+1-\log|a_i|_v)/E$ at **each** infinite place.
* At each finite place, realize weights recovering the full valuation mass of the original triple. The sum of the unweighted costs can exceed the local radical by at most one three-hundredth of the mass.

These are the remaining inputs for the checked chain. The earlier [arithmetic audit](audit-effective-height.md) also explores a six-factor variant. This endpoint uses all exponent groups.

## Proposed proof of the remaining input

The following argument is on paper. The [weighted box lemma](WeightedIdeal.lean) and the numerical valuation grouping in [groupAt](ProbeSaving.lean) have been checked separately. Their application to the ideal factorizations and the passage to **LocalFactors** are outstanding.

At each prime ideal with order $t>0$ in $(a_i)$, assign $\lfloor(t-1)/E\rfloor$ copies to group $E$ and one copy to group $1+((t-1)\bmod E)$. Let $I_{ie}$ be the resulting ideals. Thus $\prod_e I_{ie}^e=(a_i)$. Put
$$
 w_{ie}=\log N(I_{ie})/d,\quad M_i=\sum_e e w_{ie},\quad
 F=1+h+\log d,\quad L_0=5F .
$$
The norm formula identifies $M_i$ with the mean log absolute value of $a_i$, counting a complex pair twice. Write
$$
 B_{ie}=w_{ie}+[e=E](H+1-M_i)/E,\qquad
 \lambda_{ie,v}=w_{ie}+[e=E](\log|a_i|_v-M_i)/E .
$$
The balance of the first two entries and the triangle inequality give $M_i\le H+\log 2$. The weighted sums of $B$ and $\lambda$ are respectively $H+1$ and $\log|a_i|_v$.

Apply **lucasBoxes** to the inverse fractional ideal $I_{ie}^{-1}$ with log radii $-\lambda_{ie,v}$. The needed volume identity follows from the mean of $\lambda$ and multiplicativity of the ideal norm. This gives $u_{ie}\ne0$ in the inverse ideal with $\log |u_{ie}|_v+\lambda_{ie,v}<L_0$.

For one group drop the indices. Put $J=(u)I$ and $r=N(J)$. The ideal $J$ is integral and contains $r$ because its quotient ring has order $r$. Hence $g=r/u$ belongs to $I$. The log of $r$ equals the sum over embeddings of the errors $\log |u|_v+\lambda_v$. It lies between zero and $dL_0$. Subtract one summand for the chosen embedding, even at a complex place. This gives the useful upper bound
$$
 \log |g|_v \le \lambda_v+(d-1)L_0.
$$
It avoids estimating the reciprocal of a tiny conjugate directly.

Let $D_i=\prod_e r_{ie}^e$, $D_0=\prod_i D_i$ and $c_i=a_i\prod_e u_{ie}^e$. The ideal identity gives $c_i\in\mathcal O_K$. Its log house is at most $E^2 L_0$ by cancellation of the weighted $\lambda$ terms. Replace $g_{i1}$ by $g_{i1}c_i(D_0/D_i)$ and leave the other groups alone. This yields the desired common multiplier. Every factor stays in its assigned ideal. The correction costs at most $E^2 L_0+3dE^2 L_0$ and $\log D_0\le3dE^2 L_0$. Including the original error, $U=100E^2dF$ suffices. **lucasBoxes** proves $U\le H/C^{67}$ with these constants.

Finally a prime ideal divides at most one original entry by coprimality. Choose that block and set each finite weight to its assigned multiplicity times $\log N\mathfrak p/\deg(v)$, where $\deg(v)$ is ramification index times residue degree. This uses the upstream absolute value extending the usual rational one. At places with no support take zero weights. Ideal membership gives the required inequalities for the new factors, even when clearing introduces extra divisibility. This last observation is essential since the radical and mass constraints refer to the original triple.

## Reproduction

Use the pinned [effective build](effective-review.md#reproduction) with Lean 4.34.1. Keep **out** pointing to the generated price tree and **lucas** to the Lucas build. Set **effective** to the directory printed by the updated check-effective.sh after running both phases. In the same shell and notes directory, with the Lake build in **build**, run

~~~sh
set -e
(cd "$build" && lake build \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallGenerators:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings:olean \
  +OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost:olean \
  +Mathlib.NumberTheory.NumberField.Norm:olean)
export LEAN_PATH="$(cd "$build" && lake env printenv LEAN_PATH)"
sh check-construction.sh "$out" "$lucas" "$effective"
~~~

The [script](check-construction.sh) lists 27 modules, including two earlier auxiliary modules. The saved run compiled the new modules in working directories and replayed the 27 modules in three batches. The printed axiom reports contain only propositional extensionality, classical choice and quotient soundness. **TargetConstruction** is a theorem argument and therefore does not appear as an axiom. A proof of that argument is still required.
