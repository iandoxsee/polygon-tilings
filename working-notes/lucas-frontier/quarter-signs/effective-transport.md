# Simultaneous transport for one algebraic target

> **Original draft.** See the [combined review](effective-review.md) for the checked conditional result, revised parameters and remaining hypotheses. Use the [two boxes and localized masks](audit-transport.md) in place of the original single pad and use the revised digit lengths in the review.

[Statement and application](effective-tail.md) · [Modified Lean price proof](algebraic-price.py) · [Check log](algebraic-price.txt)

**Proof draft.** The new step in the proposed effective Lucas bound is to use the integral folding construction with the horizontal packets of the varying-field proof. In particular the far box is folded **before** moving its integer nodes into the number field. This avoids applying the integer repair result to nonintegral masks. This note gives the argument and quantitative checks. The [Lean checks](#formal-checks) cover the price modification and several intermediate implications. The whole construction still needs review.

Use the notation and bounds of [§§1–2](effective-tail.md#2-parameters-and-the-price-obstruction), including the fixed parameters $s,b,\chi$, and write **A** for [ABC](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ABC), **L** for [Vojta/Unbounded/LinearForms](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms), **Fold** for [A/Effective/Fold](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ABC/Effective/Fold). We use the finite lemmas in these sources, including their conventions for packet ranks and normalized local prices.

## 1. Required matrices

Use **A/Scale** with $S=s$, $n_{\rm ch}=b^6$ channels, $B=s^{200}$, aperture $a=s^{-7}$ and saving $1/s$. The target and replacement heights are $h_*=TH$ and $h_\ell=TH/\chi$. Take the signs of **A/Polar** as in **A/Effective/Assembly**, applicable since the axis bound $b^3$ is a power of two and $n_{\rm ch}$ its square. For one channel write $y_i$ for the signed sum of the coordinates of label $i$. It has log house at most $3H/b$ at the target and $b^{31}(2d)^{15}F$ elsewhere, and $y_*-y_\ell\in\ell^s\mathcal O_K$.

Take the univariate Taylor shape of **L/Central/JetIndex**. There are $s$ monomials of degree below $s$ and the weight blocks are singletons in increasing order, so the mask group is the same upper unitriangular group $G$ of size $s+1$ used in **Fold**. Write $C(y)=1+yE_{0s}$ for the central translation. Use the robust horizontal packets in **L/HorizontalPacket/Existence**. Its proof needs only $q\ge s^3$ at this stage. By **L/HorizontalPacket/Lines**, restriction to integer masks gives the strong packets needed for **Fold**.

For clarity, a trip from a list $x$ to an equally long list $z$ has a nonsingular matrix $R$ over $\mathcal O_K$. Its cost bounds the log of the maximum absolute row sum at every embedding. Its leakage is an upper bound for the rank of the block matrix
$$
 (\,\bar R_{uv}(\mathcal F(gx_v)-\mathcal F(gz_u))\,)_{uv}
$$
divided by the list length and by the number of packet columns, for every left translation $g$ at all sufficiently large certificate primes. Here $\mathcal F$ denotes the packet matrix and masks are reduced in the Witt ring. This is **L/AlgebraicTransport/Basic**. Integer trips retain this property after extension to algebraic masks for the left multiplier, since $\mathbb Z\to W_s(\mathbb F_p)$ is onto and every unitriangular mask lifts entrywise. The matrix reduction is by the base slot. Only split certificate primes are needed.

A family trip uses one trip for each label with replacement matrix congruent to the target matrix modulo $\ell\mathcal O_K$. Costs and leakages add under composition by the row norm and the rank inequality for the telescoping discrepancy. Batching by direct sum takes maxima. Simultaneous reindexing uses the same permutations in all labels. Left translation is free and may depend on the label. A match outside a fraction $\delta$ of the indices is a trip with permutation matrix, zero cost and leakage $\delta$. A ride supplies both directions, with no requirement that its matrices be mutual inverses. These facts follow directly from the displayed matrix and **Fold/CongruentTransport**.

We will produce a common trip from the start to the hub and a family trip for each channel from the hub to its translate by $C(y_i)$. Each is allowed cost $h_i/(8sn_{\rm ch})$ and respectively leakage
$$
 e^{-s^{195}},\qquad e^{-s^{211}}.
$$
We use the same start and hub as **Fold/BoxScales**. Their log scales are $512s^{196}$ and $A\in[s^{214},2s^{214}]$. A box of log scale $L$ has integer entries in $[0,\lceil\exp((j-i)L)\rceil)$ above the diagonal. The lists are uniform repetitions. The two box log cardinalities are at most $s^{200}$ and $s^{220}$ by **A/Transport/BoxSpec**.

## 2. A fixed shift encoding all labels

Let $\theta$ be the nonzero generator in [§3](effective-tail.md#3-integral-factors-with-prescribed-archimedean-sizes). Put $D=sd$ in this note. There is a single integer $A_0\ge1$ and a $\mathbb Z$-linear choice of integral polynomials $f_y$ of degree at most $D$ such that
$$
 f_y(t+U)\equiv y\bmod U^s,\qquad t=\theta/A_0 .
$$
Both $\log A_0$ and the increase from the log house of $y$ to the log coefficient sum are bounded by $b^{10}(2d)^{10}F$, taking the positive part of log house and treating zero separately.

Indeed interpolate a polynomial $P_y$ of degree at most $D$ with zero constant term and these jets at all conjugates of $\theta$ with values the corresponding conjugates of $y$. The square matrix has entries $\binom{j}{r}\theta_v^{j-r}$, $1\le j\le D$, $0\le r<s$, zero when $r>j$. It is invertible by counting zeros including the one at zero. Equivariance gives rational coefficients. The square of its determinant is a nonzero rational integer by permutation of the rows in blocks. Use its absolute value for $A_0$. Cramer's rule shows $A_0 P_y$ integral. For a direct bound put $U_0=D\log D+D^2(1+\log^+|\theta|_{\rm house})$. The determinant has log absolute value at most $U_0$ and any replaced determinant at most $U_0+\log^+|y|_{\rm house}$. Its square being integral gives a lower bound one for the absolute determinant. Now $f_y(Z)=P_y(A_0 Z)$ is integral since the constant term is zero, and the stated bound follows from $(2D+2)U_0+\log(D+1)$. Crucially $f_{y_*}\equiv f_{y_\ell}\bmod\ell^s$ coefficientwise by linearity on the full ring of integers.

Put $\sigma=1/b$, $r=\lceil2D/\sigma^2\rceil$, $\nu=\lfloor\sigma q\rfloor$ and take colors $c\in\{0,\ldots,b\}^r$. At label $i$ paint the polynomial
$$
 P_{ic}(Z)=\sum_{j=0}^{r-1}c_j f_{y_i}(Z-j).
$$
Let $M_{ic}(x)$ be the Taylor matrix of **L/Central/TaylorMatrix**, with first column $(1,0,\dots,0)^t$ and remaining columns the Hasse coefficients in decreasing order $s-1,\ldots,0$ at $x$ of the rows $P_{ic},Z^{s-1},\ldots,1$. This matrix is unitriangular. The relative increment from $x$ to $x+u$ in entry $(a',b')$ is divisible by $u^{b'-a'}$, by Taylor expansion of the normalized row. This is the horizontal curve condition of degree $D$.

Write $U_i(c,j)=M_{ic}(j)$ and $V_i(c,j)=M_{ic}(j+t)$. The former are integer masks, congruent entrywise modulo $\ell^s$ between target and replacement. Their log entries at the target are at most $4H/b$ and at replacements at most $H/\chi^{50}$. Indeed the additional log cost of the paint and evaluation is bounded by $2\log(r(b+1))+2D\log(4r+4)$ on top of the encoding cost, so (2) applies. The latter masks are over $K$. Increasing $c_j$ by one at node $j$ multiplies $V_i(c,j)$ by $C(y_i)$ simultaneously at every label. Cyclically increasing this color therefore gives a match with leakage $1/(b+1)$, by **L/Central/Grid**.

For fixed $c$, repeat each of the $r$ nodes $\nu$ times. The horizontal Hermite ride from $U_i$ to $V_i$ has leakage at most $10s^3\sigma/a$ and cost at most
$$
 10r\nu(\log(2+r)+b^{11}(2d)^{10}F)<qH/\chi^{40}.
$$
In **L/AlgebraicTransport/HermiteBounds** the conditions are $\sigma\le a/(2s^3)$, $\sigma q\ge s^3$, $\nu\le\sigma q$ and $4Ds^2q\le(2s^3\sigma/a)r\nu$. They follow from $\nu\ge\sigma q/2$ and the chosen $r$. The proof uses certificate primes at least $r$, with the denominator of $t$ invertible. The [commonShift lemma](CommonShift.lean) verifies the order of these quantifiers. The **same** cleared matrices work at all labels because they are constructed from the shift $\theta/A_0$, node count and multiplicity alone. The curve only enters the leakage proof. The backward direction uses $-\theta/A_0$. No division by an auxiliary simulation prime is required. No assertion of matching on the integer grid after an algebraic shift is needed.

## 3. Two sizes of repairs on the same pad

This section explains the variation of the parameters in **Fold**. We need a helper of height proportional to $H$ with a small fixed coefficient. Smaller powers of $H$ do not cover a root field of arbitrarily large discriminant.

Choose the first scales on the expansion grid from the hub at or above $H/\chi^3$ and $10H/b$, respectively. Call them $L_{\rm pad}$ and $L_{\rm far}$. Each is at most twice its lower endpoint and at most $H=X^{1000}$. The grid ratio is $1+1/(8s)$. We have $L_{\rm pad}\ge X^{100}$ by (2). Use a pad $B_j$ consisting of uniform repetitions of the box at $L_{\rm pad}$.

**Ordinary repairs.** Retain the original parameters of **Fold/CongruenceBridge** for masks of log size at most $X^{10}$. The lower scale bound $L_{\rm pad}\ge X^{100}$ is all its stability and repair estimates use. Its upper scale bound was used for the pad cardinality alone. Replace the pad log-cardinality bound by $X^{1100}$, using $4s^3 L_{\rm pad}$ for the box and the slot counts below. The only later use of that field of the pad is in the total dimension estimate in **Fold/NetworkConstruction**. In particular **Fold/ElementaryMove** and **Fold/BoxExpansion** retain their cost and leakage estimates. Ordinary repairs cost at most $qX^{200}$ with leakage at most $X^{-50}$. The pad matches its right translates by these small masks within $X^{-50}$.

**A single additional repair in each direction.** We need the following larger version only at the far box. For integer masks $x,y$ of log size at most $H/\chi^{45}$ with $x\equiv y\bmod\ell^s$, there is a trip from $(B_j x)_j$ to $(B_j y)_j$ with matrix the identity modulo $\ell$, cost at most $qH/\chi^{30}$ and leakage at most $b^{-1/2}$. Here and throughout, an identity modulo $\ell$ means congruence of the transport matrix itself.

To check this quantitatively repeat **Fold/CongruenceBridge** with Hermite parameter $1/b$ and letter log bound $W=H/\chi^{40}$. Use an independent slot factor for this repair and retain the slot factor of the ordinary repair. For each parameter $u=X^{-80},b^{-1}$ the respective slots have at most $12s^2/u^2$ nodes and at most $uq$ copies, chosen by **A/Transport/HermiteMain.choose_parameters**. Both meet $s^3\le uq$, $u\le a/(2s^3)$ and have node counts below $\ell$. The log of the product of the two slot counts is below $X^3$. Each repair acts with the other slots held fixed.

* The entries of $x^{-1}y$ have log size below $W$. For $V=H/\chi^{45}$ the explicit bound from **Fold/IntegralWord** and **Fold/SmallMasks** is $s+\mathrm{wordLength}(s)(s+V)+V<W$. **Fold/IntegralWord** writes it as at most $(s+1)^2 8^s\le e^{s^2}$ simple transvections with parameters divisible by $\ell$ and log size at most $W$. The $s$th power in the original congruence supplies the divisibility for each root of step at most $s$.
* The pad box matches right multiplication by each letter, by $x$ or by a Hermite node offset within $b^{-2}$. Indeed all these log sizes are below $L_{\rm pad}/2$, so the right boundary estimate in **A/Transport/BoxBoundary** gives at most $\exp(-L_{\rm pad}/(64s))$ as in **L/Central/GridEnvelope**.
* For one letter insert the node offsets by matching. Use **Fold/HermiteBridge.hermite_idTrip** and undo the offset permutation after the move. The letter parameter is divisible by $\ell$, so the corrected matrix is the identity modulo $\ell$. For $m'$ nodes and $\nu'$ copies its cost is bounded by
$$
 10m'\nu'\log(2+m'+e^W)+\log(1+\ell m'\nu')<qH/\chi^{35}.
$$
The leakage is at most $10s^3/(ba)$ plus two matching errors. This calculation requires no bound on the absolute entries of $B_j$.
* As in the word lemma in **Fold/CongruenceBridge**, for a word beginning with one letter, rematch the ride for the tail by the first letter's permutation at **both** ends. Equality of matched masks persists after right multiplication by the tail. This conjugates an identity reduction by the same permutation. Similarly rematch by $x$ for the initial list. Each such rematch adds at most two boundary errors. The parameterized [variableRepair lemma](VariableRepair.lean) checks the construction for arbitrary $V,W$ given this inverse bound, the Hermite fit and the box margins. Take $\delta=L_{\rm pad}/(8s)$ there. Its other numerical hypotheses include $m'\le\exp W$ and $W\le L_{\rm pad}-\delta$. The total cost and leakage give the asserted bounds since $e^{s^2}(10s^{10}/b+8b^{-2})<b^{-1/2}$.

## 4. Inserting the algebraic move into the folded path

Use **Fold/Encoding**. Write $\operatorname{rep}_*(g)=g$ and let $\operatorname{rep}_\ell(g)$ reduce each upper entry to its least nonnegative residue modulo $\ell^s$. A folded occurrence of the integer mask $g$ means the list $B_j\operatorname{rep}_i(g)$ at label $i$.

By **Fold/BoxExpansion** and **Fold/ElementaryMove**, an expansion from log scale $A'$ (start or hub) to a grid endpoint $L'$ used here admits an ordinary ride and a folded family ride. Each costs at most $qL'e^{A'}$ at the target, with the same cost for an ordinary ride used at all labels. The folded replacement cost is at most $qX^{610}$. Leakage is at most $2\exp(-A'/(64s))$. A common repetition denominator for each expansion has log at most $X^{1100}$. These bounds use only ordinary repairs. They apply because $s^{56}\le A'\le s^{220}$ and $L'\le X^{1000}$.

Use the ordinary start-to-hub trip for the common initial matrix. For the second trip, the following lists specify the intermediate masks in order. Uniform repetitions are implicit and the letter $j$ on the pad is separate from the node index $u$.

1. Move from the hub to the pad by the ordinary expansion. Insert an independent uniform hub mask $x$ on the right of the pad by matching, giving $B_jx$. Use ordinary repairs at the replacements to obtain $B_j\operatorname{rep}_i(x)$. Here $x$ has log size at most $sA+1<X^{10}$.
2. Use the folded expansion hub-to-far to obtain $B_j\operatorname{rep}_i(g)$ with $g$ uniform on the far box. For each fixed color and node match $g$ with $gU_*(c,u)$ in the original integer box. This costs leakage at most $\exp(-L_{\rm far}/(64s))$ by §2 and the right boundary estimate. Apply the **same permutation** after folding. We reach the list $B_j\operatorname{rep}_i(gU_*(c,u))$.
3. At the target this list is already $B_j\operatorname{rep}_*(g)U_*(c,u)$. At a replacement the two integer masks
$$
 \operatorname{rep}_\ell(gU_*(c,u)),\quad
 \operatorname{rep}_\ell(g)U_\ell(c,u)
$$
are congruent modulo $\ell^s$ by §2 and the group law. Both have log size below $H/\chi^{45}$ by (2), since $\log\ell\le100\log H$. The additional repair in §3 connects them over the pad, with identity matrix at the target and identity reduction at this replacement. This is the only place where a replacement polynomial with possibly large coefficients must be reconciled with the integer fold.
4. Now the left factor $B_j\operatorname{rep}_i(g)$ is independent of the node. Apply the simultaneous Hermite ride of §2, holding this left factor and each color fixed. This gives $B_j\operatorname{rep}_i(g)V_i(c,u)$. Change the color at the current node by the cyclic permutation in §2, matching this list to its translate by $C(y_i)$.
5. Use the return trips in reverse order, all translated on the **left** by $C(y_i)$. The return repair has identity reduction by the same argument with $x,y$ swapped. The result is the starting hub list times the central shift, as required.

The [foldedInsertion lemma](VariableRepair.lean) checks the forward combination in items 2–3 assuming the repair, matching, smallness and mask congruence conditions. The matching step in item 2 is on the target box only. A separate matching permutation for each helper would not preserve matrix congruences. The algebraic move takes place after the repair, where the left factor is independent of the Hermite variable. All operations preserve simultaneous matrix congruence, including the common cleared Hermite matrices and the central left translation.

For sizes, take the product of the three repetition denominators for start-to-hub, hub-to-far and hub-to-pad. Use this common list length for the folded base lists and multiply by the pad size, color count $(b+1)^r$ and $r\nu$. Uniform-list reindexing before or after a batch is independent of labels. As in **Fold/NetworkConstruction**, the common length is divisible by the necessary box counts, the pad is uniform on its box and all common multiples are allowed. The resulting log dimension is below $3X^{1100}+X^{1100}+r\log(b+1)+\log(r\nu)<H^3$.

Each trip has ample cost budget. For the second, divided by $q$, the round trip is bounded at the target by
$$
 2(L_{\rm pad}+L_{\rm far})e^A + 2H/\chi^{40}
 < H/(8s^4).
$$
For replacements it is bounded by
$$
 2L_{\rm pad}e^A+2X^{610}+2X^{200}
       +2H/\chi^{30}+2H/\chi^{40}< H/(8s^4\chi).
$$
These are precisely sufficient since $T/q=n_{\rm ch}/s^3$. The initial trip costs at most $q A\exp(512s^{196})$, smaller still. For the second trip the total leakage is bounded by
$$
 8e^{-A/(64s)}+4X^{-50}+2e^{-L_{\rm far}/(64s)}
 +2b^{-1/2}+20s^{10}/b+1/(b+1)<e^{-s^{211}} .
$$
For the first use $2\exp(-512s^{196}/(64s))<e^{-s^{195}}$.

## 5. From the matrices to the contradiction

Compose the common matrix with each channel matrix. Log row norms add, giving the entry bound $h_i/(4sn_{\rm ch})$. Determinants remain nonzero. For each sufficiently large split certificate prime, the discrepancy for a composition is the sum of the initial discrepancy multiplied on the left by the second transport tensored with an identity, and the second discrepancy multiplied on the right by the first transport tensored with an identity. In the first summand the discrepancy being multiplied is common to every label, so even its **vertical stack** after propagation has the first rank bound. The second summand has the individual second bound. This is the split required in **A/Cost/Data**, by the calculation in **A/Assembly/Split** after reduction. It is unchanged on any list with repeated labels.

The horizontal packet aspect and polynomial dimension bounds follow from **L/HorizontalPacket/Transport.Supports** with dimension parameter $s$. The aspect ratio is at most $(8s^2/a)^{s^3}$, with log below $s^5$. Robust decoding is exactly **L/HorizontalPacket/Robustness**. In the polarization use the signs fixed in §1 and the Witt reductions of the algebraic coordinates. As in **A/Assembly/Decode**, $s^2T\le n_{\rm ch}q/10000$ and $(a+4s^2/s^{10})n_{\rm ch}q\le \rho T$. The sum appearing in the packet shift is the reduction of the signed sum by additivity. The certificate condition is inherited under restriction to any list by composition with the label map. All eventual requirements on certificate primes can be met together as the data, including every helper, are fixed first.

This gives the hypotheses of the following modification of **A/Effective/Price/RepeatedTarget.obstruction**. Change the transport coefficient ring from $\mathbb Z$ to $\mathcal O_K$, measure entry sizes at every archimedean embedding and require matrix congruence modulo $\ell\mathcal O_K$. Require the original target height, the original height floor at every label and the separation inequality between target and replacements. The proof applies the marked price increment to the target and then transfers it to one of the cheaper labels using congruence. The finite interval of prices cannot accommodate all these increments. The algebraic transport changes for the absolute values and the inverse use **L/TransportPrice/DistinguishedTerm** and **L/TransportPrice/UniformBounds**. This completes the proposed contradiction.

### Formal checks

The [local check log](tail-lean.txt) records seven statements and the replay of their three modules.

* [MovingLabels.lean](MovingLabels.lean) checks the moving integer lifts in the certificate implication, the sum repair identity and the final numerical saving from the two local bounds.
* [CommonShift.lean](CommonShift.lean) checks packet existence at fixed multiplicity and the existence of one matrix simultaneously for every admissible horizontal curve at the same shift.
* [VariableRepair.lean](VariableRepair.lean) checks a variable-size repair bound and the folded insertion. The large-scale numerical hypotheses and the actual construction of the masks are supplied on paper.


[algebraic-price.py](algebraic-price.py) derives the modified Lean modules from the pinned sources in a separate directory. The code changes the price theorem and its dependencies only, leaving the upstream checkout intact. It uses the original declaration names inside an isolated import graph. The check concerns the final price implication, including the transfer step. It does not verify the construction of the input data in this note. The main mathematical review priorities are fitting both pad scales to the stated budgets, passing from integral to algebraic masks in items 3–4, and the full assembly of the residue data. The modified price modules also passed [Lean kernel replay](price-replay.txt). The local ABC and LinearForms source trees matched all 333 and 106 Lean file hashes respectively at the linked upstream pin. The Lean variants adapt code from those sources under the [upstream license](LICENSE-openai-math.txt).

Use Lean 4.34.1 and the Lake environment of [the earlier proof](granville-proof.md#reproduction). Include the full upstream lean/OAI directory in the checkout. From this directory after that proof, run the following commands with its absolute `base` path.

~~~sh
set -e
checkout="$base/math"
build="$base/build"
(cd "$build" && lake build +OAI.NumberTheory.ABC.Effective.OneTarget:olean \
  +OAI.NumberTheory.ABC.Effective.Line.Nonvanishing:olean \
  +OAI.NumberTheory.ABC.Effective.Rational.Deduction:olean \
  +OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge:olean \
  +OAI.NumberTheory.ABC.Effective.Fold.Encoding:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence:olean \
  +OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds:olean)
export LEAN_PATH="$(cd "$build" && lake env printenv LEAN_PATH)"
out=$(mktemp -d)
python3 algebraic-price.py "$checkout/lean" "$out" >"$out/price.log"
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v $(sed -n 's/^OAI.NumberTheory.ABC\./LucasPrice./p' "$out/price.log")
local_checks=$(mktemp -d)
for f in MovingLabels CommonShift VariableRepair
do
  lean -o "$local_checks/$f.olean" "$f.lean"
done
LEAN_PATH="$local_checks:$LEAN_PATH" leanchecker -v MovingLabels CommonShift VariableRepair
~~~

The extra targets need the full upstream sources, including the log valuation modules. See the [log](algebraic-price.txt) for the isolated price check.
