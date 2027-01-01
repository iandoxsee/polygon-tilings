# Independent audit of the effective transport

I checked the [transport draft](effective-transport.md) against the [pinned sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory). Below **F** denotes ABC/Effective/Fold and **L** denotes Vojta/Unbounded/LinearForms. I found two places where taking the draft literally at the Lean interface would fail. Both have direct repairs. The quantitative checks below are on paper. The full effective height theorem still needs verification.

## 1. The large box cannot serve directly as the existing pad

**F/Padding.lean** requires log cardinality at most $X^{200}$. A uniform list covering the box of log scale $H/\chi^3$ already has log cardinality at least $X^{1000}/\chi^3>X^{200}$ by (2) in [the main draft](effective-tail.md). Raising that field as suggested in the transport draft entails porting upstream definitions.

There is a way to retain all original fields and expansion theorems. Use **two separate boxes**. Write $S_k$ for the masks of a small pad from **F/CongruenceBridge.lean:166–182** at $X^{100}$, and $B_j$ for the large box at $L_{\rm pad}$ repeated with only the large repair slots. Use **F/ElementaryMove.lean:156** and **F/BoxExpansion.lean:202** on the small pad. The three box expansions in the draft are unchanged. Only the plain rides are used from start to hub and hub to large box. The hub to far box ride uses the small pad on the folded lists.

After the plain ride to $B_j$, the excursion for one fixed color and one node, at label $i$, is

$$
 B_j\to B_jS_k\to B_jS_k\operatorname{rep}_i(x)
 \to B_jS_k\operatorname{rep}_i(g)
 \to B_jS_k\operatorname{rep}_i(gU_*)
 \to B_jS_k\operatorname{rep}_i(g)U_i.
$$

* The first arrow is a common matching for fixed $k$, from **ABC/Transport/BoxBoundary.lean:171**. The small pad has log entries at most $sX^{100}+1<L_{\rm pad}/2$.
* For the next three arrows hold $j$ fixed. Apply the small-pad connection, folded expansion and target permutation, all translated on the left by $B_j$. The far matching uses one permutation across all labels.
* At the last arrow hold $k,g$ fixed and use the large repair over $j$. Its arguments are $S_k\operatorname{rep}_\ell(gU_*)$ and $S_k\operatorname{rep}_\ell(g)U_\ell$. Reduction is multiplicative and $U_\ell\equiv U_*\pmod{\ell^s}$, so they agree modulo $\ell^s$. The entry log bound for both is at most
$$
 2s+sX^{100}+1+100s\log H+H/\chi^{50}<H/\chi^{45}
$$
by **F/SmallMasks.lean** and (2). This does not require any estimate on $g$ before reduction. At the target use identity. The reverse direction interchanges the repair arguments and reverses the matches and rides.

[**NestedPads.lean**](NestedPads.lean) checks both directions of this excursion, allowing arbitrary repair bounds and the original small pad. The matching, size and repair hypotheses are explicit. [**VariableRepair.lean**](VariableRepair.lean) supplies the general identity repair implication. The front factor $B_j S_k\operatorname{rep}_i(g)$ in the last list is independent of the node, even though the matrices reaching that list can depend on the node.

## 2. The ambient ring and the color permutation

A field $K$ of characteristic zero has no unital ring homomorphism to the finite Witt ring. Instantiating the ring of the intermediate masks as $K$ in **L/AlgebraicTransport/Basic.Good** would make the leakage condition vacuous. Use $\mathcal O_K[1/A_0]$ for the masks, retaining $\mathcal O_K$ for the transport matrices. The identity for the shifted jets over $K$ holds in that subring by injectivity. **L/AlgebraicTransport/ChangeOfRings.lean:35,81** gives both extension from integer trips and descent for integral endpoints. The latter preserves the very same matrix. Exclude only certificate primes dividing $A_0$ in this descent. The auxiliary replacement primes $\ell$ may divide $A_0$.

To check this last point, let $\Delta$ be the interpolation determinant. Set $A_0=|\Delta^2|$. The interpolation solution for integral $y$ is rational by uniqueness and Galois invariance. For each coefficient the product by $\Delta^2$ is an algebraic integer by Cramer's rule, hence a rational integer. The zero constant coefficient makes $P_y(A_0 Z)$ integral. The map from $\mathcal O_K$ to these integer polynomials is additive, so $y_*-y_\ell=\ell^s w$ implies $f_{y_*}-f_{y_\ell}=\ell^s f_w$. There is no cancellation modulo $\ell$ of a denominator.

The matching statement **L/Central/Grid.lean:87** by itself gives a permutation after fixing a polynomial. For congruences one needs a permutation chosen before the polynomial. [**CommonTurn.lean**](CommonTurn.lean) verifies this stronger conclusion in matrix form. Increment the color at the node cyclically. The matrix uses the inverse permutation on its input since incrementing gives the translated mask. A fraction at most $1/(b+1)$ wraps, and the matrix is shared even if the encoded values vanish. The arbitrary common left factor commutes with the central translation. The two Hermite moves can use [**CommonShift.lean**](CommonShift.lean) on the curve and its translate, with shifts $t$ and $-t$ respectively. Every operation here preserves the matrix congruences, by ordinary matrix multiplication and common block reindexing.

## 3. Cost, dimensions and rank checks

The only new leakage is twice the outer boundary, at most $2e^{-L_{\rm pad}/(64s)}$. This fits the original slack since $L_{\rm pad}\ge X^{100}$ and $X\ge e^{b^{10000}}$. It has zero height cost. Use an extra factor of the small pad cardinality for the base list, increasing the log dimension bound by at most $X^{200}$. Reindex the uniform far list as a box times a repetition factor by **ABC/Transport/EvenFibers.exists_prod**. The common length is divisible by the required expansion denominators both before and after adjoining the small pad.

For the large repair, **ABC/Transport/HermiteMain.lean:32** gives $m'\nu'\le12s^2bq$ and $m'<\ell$. With $W=H/\chi^{40}$ the letter budget is at most $240s^2bqW+O(\log H)$, where the second term is at most $110\log H$ from $\ell\le H^{100}$ and $q\le H^4$. Multiplication by $e^{s^2}$ still fits $qH/\chi^{30}$. For the algebraic move $r\nu\le 3sd b q$. Its bill divided by $q$ is below $b^{15}(2d)^{12}F<H/\chi^{40}$ by (2). In particular neither estimate requires an upper bound on $h$ purely in terms of $n$.

Finally, the first discrepancy $\Delta$ must actually be common to the labels. Use one fixed plain start-to-hub matrix on the fully repeated lists for all labels and channels. For each channel the stacked first errors then factor as $\operatorname{vcat}(L_i)\Delta$, exactly the calculation of **ABC/Assembly/Split.split_of_composition** after reduction. Multiplication cannot increase rank. The second discrepancy is controlled separately at each label. From **L/HorizontalPacket/Transport.Supports**, taking $p>4s^2q+1$ gives ambient dimension at most $p^{(s+1)s^3}$, as required for **ABC/Cost/Data.Decodable**. These are eventual bounds on certificate primes after fixing all labels. They contribute no threshold to the Lucas index.

## Reproduction and scope

With the upstream project and Lean environment of the [transport check](effective-transport.md#formal-checks), ensure the Lake targets for OAI.NumberTheory.ABC.Effective.Fold.PaddedPath and OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid have been built. Run from this directory.

~~~sh
set -e
out=$(mktemp -d)
for name in NestedPads CommonTurn
do
  lean -o "$out/$name.olean" "$name.lean"
done
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v NestedPads CommonTurn
~~~

[Excursion log](nested-pads.txt) · [Permutation log](common-turn.txt)

The new Lean results check two intermediate implications. The [assembly](EffectiveAssembly.lean) now works from the stated matrix data. The quantitative instantiation and construction of those matrices remain open. See the [combined review](effective-review.md).
