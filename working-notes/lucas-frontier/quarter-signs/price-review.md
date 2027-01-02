# The least internal scale allowed by the effective ABC parameters

[Lean proofs](PriceReview.lean) · [Check and replay](price-review-checks.txt) · [Previous cutoff](effective-granville.md) · [Field budget](FieldBudget.lean)

The new bound still works for the **stronger** conclusion of multiplicity exactly one. For every admissible Lucas pair, the bound is uniform in both coefficients and the factorization of the index. Use natural logs and put
$$
 s_* = \lceil \exp(4000)\rceil,\qquad
 b_* = 2^{\lceil s_*^{300}/\log 2\rceil},\qquad
 N_* = 2^{1443 b_*^{10000}}.
$$
In the namespace Granville.PriceReview, **sharpTail** proves NewPrime at every $n\ge N_*$. The coefficient window **exceptionWindow** and the odd-multiplicity equivalence **aboveThirty_iff** use the same new base. In particular, once $n\ge 2^{110 b_*^{100}}$, failure forces both the index and the coefficient bounds of the previous window with $b_*$ substituted. Smaller indices continue to require all coefficients. No assumption on the quartet method enters these results.

## Gain and barrier

**saving** proves $b_*^{2^{8700}}\le b_{\mathrm{old}}$, where $b_{\mathrm{old}}=2^{2(2^{5800})^{300}}$. Indeed $s_*\le 2^{5771}$, and rounding the exponent in $b_*$ upwards still costs at most $2s_*^{300}$. The comparison follows from $300(5800-5771)=8700$. The new bound remains astronomical.

More importantly **setup_iff** proves, for any real $H>0$,
$$
  (\exists p:\mathrm{Setup},\ p.H=H)
  \quad\Longleftrightarrow\quad
  \log H\ge 1000 b_*^{10000}.
$$
This identifies an exact barrier to further optimization of the parameters in this interface. It makes no optimality claim about the index cutoff or about alternative methods.

The [Lucas setup](HeightCriterion.lean) forces $0<\epsilon\le 1/100$ and $40\le\epsilon\log s$. The [OpenAI parameters](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ABC/Effective/Params.lean) require the digit parameter to be a power of two at least $\exp(s^{300})$, then $X\ge\exp(b^{10000})$ and $H=X^{1000}$. Thus any such setup has $s\ge s_*$ and $b\ge b_*$. For sufficiency take those minimum values, $\epsilon=1/100$, $X=H^{1/1000}$ and the original rounded probe degrees. For the Lucas application the proof separately builds the factorization and transport inputs at these values. The exact equivalence by itself concerns the numerical setup only.

The radical comparison occurs **after** the setup has been chosen. If a proof only improves that last comparison by using even valuations, the lower bound on $\log H$ persists. For example, a prime of valuation exactly two contributes half its log mass to the radical, with equality, so pure parity does not uniformly improve the half-mass inequality. A meaningful next change would have to bypass or reprove a scale constraint, or exploit a separate arithmetic obstruction before using the height theorem.

## Reproduction

Use the pinned Lean 4.34.1 build and LEAN_PATH for [AboveThirty](effective-granville.md#verification), including that module's output directory. From this directory run

~~~sh
out=$(mktemp -d)
lean -o "$out/PriceReview.olean" PriceReview.lean
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v PriceReview
~~~
