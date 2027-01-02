# A smaller uniform cutoff for a primitive divisor of multiplicity one

[Endpoint](Scale37.lean) · [Integer comparisons](Tower37.lean) · [Lean changes](scale37.patch) · [Build](check-scale37.py) · [Checks](scale37-checks.txt) · [Previous bound](height27.md)

Write $T(x)=\lceil\exp(\exp(\exp x))\rceil$. For every admissible integer Lucas pair, **every index $n\ge T(68805)$ has an odd primitive prime divisor occurring exactly once**. There are no restrictions on the factorization of $n$ or the sizes or signs of the coefficients beyond admissibility. This still leaves the interval starting at 31 and ending just below the new cutoff to address.

The sequence has $U_0=0$, $U_1=1$ and $U_{j+2}=P U_{j+1}-Q U_j$. [Admissibility](RealContact.lean) requires nonzero coprime $P,Q$, nonzero discriminant $P^2-4Q$ and $U_j\ne0$ for every $j>0$. The [conclusion](LucasEndpoint.lean) gives an odd prime $\ell$ avoiding $Q(P^2-4Q)$, dividing no $U_j$ with $0<j<n$, and satisfying $\ell\mid U_n$, $\ell^2\nmid U_n$.

## Size of the improvement

For each row set $s=\lceil e^x\rceil$, $b=2^{\lceil s^d/\log 2\rceil}$ and $N=\lceil\exp(1000b^r+2b^t)\rceil$. All logarithms are natural.

| Cutoff | $x$ | $d$ | $r$ | $t$ | Rigorous comparison |
|---|---:|---:|---:|---:|---|
| Previous | 4000 | 300 | 10000 | 7000 | $T(1200009)\le N_{\rm old}$ |
| Revised | 320 | 215 | 100 | 70 | $N_{\rm new}\le T(68805)$ |

**Granville.Scale37.exactTail** uses the smaller $N_{\rm new}$ directly. **Granville.Scale37.uniform** states the rounded tower version. The previous lower bound and revised upper bound in **Granville.Tower37** use neither height proof. They bound the integer expressions, including the cost of rounding the power of two and $s$. The separate **newLower** proof gives $T(68804)\le N_{\rm new}$. The tower still has three exponentials. The comparison estimates no density of failures below the bound.

## What made the difference

The previous [setup equivalence](price-review.md) already forced the large height before the last Lucas argument began. We changed the estimates establishing that setup. The following changes apply to the three coordinate systems needed here.

1. **Count by the sign of the deviation.** Fix the exponents in the positive Witt slots. Let $u$ be their first-coordinate weight minus its chosen center $M$, and write $A=\epsilon D$, with $D$ the homogeneous weight. The original count allowed $16u^2/A$ constraints per system. For a violation of the first test, the power index is $e=1$ and its positive integer mark $j$ satisfies $j\le -u-125A/1008$. This forces $u<0$. A violation for $e>1$ satisfies $j+Ae/2\le u$, forcing $u>0$. The inequalities include rounding, using $A\ge10000$. On the negative side the count times $A$ is bounded by $2.016u^2$ by completing the square. On the positive side a rectangle of side lengths $2u/A$ and $u$ gives $2u^2$. At zero there is no violation. The original injection into the pairs $(e,j)$ still works.
2. **Sharpen the variance.** For $z>0$, the geometric variance $e^z/(e^z-1)^2$ is at most $1/z^2$, by $e^{z/2}-e^{-z/2}\ge z$. The Lean proof derives this from the quadratic bound on the exponential. The first five reciprocal squares sum to at most $22/15$ and the rest cost at most $1/5$ by telescoping. Thus the variance bound drops from $6R^2$ to $(5/3)R^2$, where $R$ is the temperature in the weighted count.
3. **Balance the estimates.** With $H_s=\sum_{j=1}^{s-1}1/j$ take $R=(1/2-21\epsilon/170)D/H_s$. The center satisfies $(1/2-\epsilon/8)D\le M\le R H_s$. For $K$ systems the charge is at most $3.36 K R^2$. If $3.4K\le(\epsilon\log s)^2$, it is strictly less than $(21/85)A^2\le A(D-2M)$, using $(\epsilon\log s)R<A/2$. The count is strict, so we can take $K=3$ directly. Then $3.4K=10.2<3.2^2$. This replaces the previous sufficient condition $40\le\epsilon\log s$ by $3.2\le\epsilon\log s$. At $\epsilon=1/100$ we can use $s=\lceil e^{320}\rceil$. The nonvanishing argument still has $12\le\epsilon s$, proved separately.
4. **Spend the large parameters only where needed.** The digit parameter now requires $b\ge\exp(s^{215})$ and the height scale $X$ requires $X\ge\exp(b^{100})$. The estimates that need $\exp(s^{300})\le X$ follow directly from $s^{300}\le b^{100}$. They previously passed through the stronger $\exp(s^{300})\le b$. The transport proof separately bounds the local error $\exp(-L/(16s))$ by $1/b$ before combining errors. The unchanged field estimate needs $75b^{100}\le\log n$. This fits under the new leading term $1000b^{100}$. The prime split at $b^{70}$ preserves the old cost ratio $1.387\cdot30/70<0.595$.

The **heightFloor** theorem proves $H\ge\exp(\exp(\exp(68804)))$ for every setup using the revised interface. Here $H$ is the target log-height. This puts a lower limit on the height parameter only. It gives no evidence that any Lucas sequence fails at any index above 30.

The main remaining factor on the three-log scale is $320\cdot215$. In the current construction the mask budget is $s^{200}$ and the required error involves $\exp(-s^{211})$. The transport scale in **Effective.Fold.BoxScales** is of order $s^{214}$. Lowering those linked powers is a more promising next target than optimizing the term $2b^{70}$. No optimality is claimed.

## Reproduction

The patch is a Lucas-specific variant of the [OpenAI math Lean sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) at a2bbc6fd79ca59f967fa6599169d1e688ca75185, Apache 2.0, together with changes to this project's height proof. It specializes the auxiliary theorem to three systems. Original source files remain unchanged. The generated modules keep the original declaration names, so use a separate Lean process from the original height modules. Upstream overview comments describe the original estimates.

Use Lean 4.34.1 and complete the [AboveThirty build](effective-granville.md#verification). Keep **build** set to the pinned lean directory, **out** to the generated LucasPrice parent and **above** to the output of check-above-thirty.sh. From this directory run

~~~sh
export LEAN_PATH="$out:$LEAN_PATH:$lucas:$effective:$construction:$above"
python3 check-scale37.py "$build" "$out"
~~~

The driver patches isolated copies, redirects imports within the variant, checks the [source hashes](scale37.sha256) of all 72 generated modules, compiles them and the two new modules, and invokes leanchecker. The option **--prepare-only** checks source generation without compilation. The recorded run used staged builds and grouped replays of the same sources, with leanchecker and its replayFromImports function. The axiom reports and kernel replay are checks within Lean's trust model.
