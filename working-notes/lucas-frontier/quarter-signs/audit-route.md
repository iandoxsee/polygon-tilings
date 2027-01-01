# Independent check of the painted masks

> See the [combined transport review](transport-review.md) for the current proof boundary, revised degree and scale choices. The checked endpoint now takes only the target factorization as an input.

I tested the interface between [simultaneous transport](effective-transport.md), the [two-box correction](audit-transport.md) and [AtScale](FieldBudget.lean). The main quantitative risk I found was the log-size bound used to insert the integer Taylor matrices into the far box. There is a repair that uses an earlier step in the upstream estimate. [PaletteAudit.lean](PaletteAudit.lean) verifies it and the resulting two-way insertion. See the [replay](palette-replay.txt).

## A loss of a factor of the digit count

Use the notation $D=sd$, $b$ digits, $m=2Db^2$ Hermite nodes, $b+1$ colors per node and one variable. Here $d$ is the field degree and $m$ denotes the node count only. The input polynomial has coefficient sum at most $\exp W$. The public [palette_bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Central/CoefficientBounds.lean) yields log bound $(1+3B+b)W$, with $B\ge m/D=2b^2$. At the target, even using $W=3H/b$ gives a bound above $18bH$. The guaranteed margin for the far box is only $5H/b$. This estimate cannot certify the required match.

The intermediate estimates **paint_norm** and **motion_size** keep the loss additive. Their composition gives
$$
 W+m+b+2Dm\le W+7D^2b^2 .
$$
The Lean lemmas **palette_additive** and **palette_univariate** prove this estimate for every color and node. No factor depending on the node count multiplies the input log height.

The following checks explain how to instantiate the bounds, conditional on the proposed coefficient estimates. Write $F=1+h+\log H$, $C=b^{10}(2d)^{10}F$. The added term $7D^2b^2$ is at most $C$ since $s\le b$. Given target input bound $3H/b+C$, the mask costs at most $3H/b+2C<4H/b$ by **room**. A helper input bound $b^{31}(2d)^{15}F+C$ gives a mask cost below $H/\chi^{50}$. Both estimates allow arbitrary coefficients subject to **room**.

## Matching, reduction and the two boxes

* **singleJetIndex** realizes exactly $s$ Taylor columns for one variable. **palette_div_of_additive** gives the required polynomial difference as $\ell^s$ times an integer polynomial for every additive encoding applied to congruent shifts. **palette_congr** passes this through painting and Hasse evaluation. No inverse of the shift denominator modulo $\ell$ is used.
* **repeat_match** lifts a matching through any uniform repetition. After reindexing into a product, the permutation acts on the box while fixing the repetition index. Its exceptional proportion is unchanged. **repeated_boundary** applies this to any mask of log entry size at most half the box scale $L$. Taking $\delta=L/(8s)$ gives leakage $\exp(-L/(16s))$.
* **nested_small** bounds both masks that enter the outer repair by $2s+sL_{\rm small}+X^2+W_{\rm helper}$, where $W_{\rm helper}$ now bounds the painted helper mask. This needs no height bound on the unreduced far mask or on the full target product. At $L_{\rm small}=X^{100}$ and $W_{\rm helper}\le H/\chi^{50}$ the bound is below $H/\chi^{45}$ because $s\le X$, $H=X^{1000}$ and $X\ge\exp(b^{10000})>\chi^{100}$.
* **nested_palette** combines these checks with [nestedPads](NestedPads.lean) in both directions. Fixing the color and node leaves one family trip across all labels with the same input indexing. The left factor at the far endpoint depends on the label and the repeated boxes alone. Batching over the colors and nodes therefore preserves the independence required by the central move.

## Verification boundary

I found no counterexample to the quantifiers in **AtScale**. The calculation above is conditional on the coefficient bounds and the scale and cost choices. **nested_palette** takes the small pad, a folded expansion, the identity repairs over a repeated large box, and the indicated numerical bounds as inputs. It establishes a specific part of the route. An unconditional theorem needs actual instances of those inputs and the remaining arithmetic data.

For reproduction use the [pinned environment](effective-review.md#reproduction) with NestedPads.olean on LEAN_PATH and build OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds in the Lake build directory. From this directory run

~~~sh
set -e
audit=$(mktemp -d)
lean -o "$audit/PaletteAudit.olean" PaletteAudit.lean
LEAN_PATH="$audit:$LEAN_PATH" leanchecker -v PaletteAudit
~~~
