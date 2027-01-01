# Audit of the explicit Lucas threshold

[HeightWindow.lean](HeightWindow.lean) · [Kernel replay](window-replay.txt) · [Residual integrality](ResidualIntegral.lean) · [Residual replay](residual-replay.txt)

I traced [uniform_of_target](TargetFactors.lean) back to the actual recurrence in [LayerPrimitive](LayerPrimitive.lean) and [NewPrime](LucasEndpoint.lean). The conclusion requires an odd prime first appearing at the indicated positive index, avoiding $Q$ and $P^2-4Q$ and dividing $U_n$ exactly once. [Admissible](RealContact.lean) requires $P,Q$ nonzero and coprime, distinct roots, and all positive terms nonzero. The theorem takes **TargetConstruction** as an argument. This audit examines the implication with that argument supplied.

## Why the index cutoff works

Fix the split $n=mk$ with $L$ listing the prime divisors of $k$ outside $m$, put $h=\operatorname{ht}(\alpha/\beta)$ and $H=kh$. Define
$$
 B=6+\sum_{p\in L}k/p,\qquad J=2\log(2n)+(|L|+3)\log2 .
$$
[raw_rad](Discard.lean) bounds twice the radical by $H+Bh+J$ if there is no simple witness. [peel_bounds](ExplicitSplit.lean) gives $B\le0.02k$ and $J\le k/300$. Because $h\ge1/3$ these imply $2R\le1.03H$. The height bound gives $R>0.802H$. I found no gap in this comparison or in its quantifiers.

For the factorization step, **residualIntegral** proves that $a\prod_j u_j^{e_j}$ is integral whenever $\prod_j I_j^{e_j}=(a)$ and $x u_j$ is integral for each $x\in I_j$. The proof uses additive induction in products of ideals. It works for nonprincipal ideals.

## Below the uniform cutoff

The proof needs only $Bh+J\le0.604H$ for the final contradiction. **effectiveAtHeight** allows this single inequality in place of the two separate bounds. It has no index cutoff beyond $n>3$ but still requires the height and field budgets for the chosen split.

Write $s=2^{5800}$, $b=2^{2s^{300}}$, $\chi=2^{b^{100}}$ and
$$
 A(d)=b^{1000}(2d)^{100}\chi^{100}.
$$
The following restrictions apply to the current construction.

* **setup_floor** proves $\log H\ge1000b^{10000}$ directly from any setup. Very large coefficients can help with this.
* **room_floor** proves $k>A(d)$ directly from the field budget when $H\ge1$. Increasing $h$ alone cannot overcome this restriction. This is a limitation of the present proof method. It gives no evidence of an exception at smaller indices.

**fixedWindow** proves an explicit complementary result. For a split with $B<0.604k$, choose $A\ge A(2m)$ with $0<A<k$. Set
$$
 r=\frac{2A}{k-A},\qquad
 t=\max\left\{r(1+\log k+\log r),\
 \frac{\exp(1000b^{10000})}{k},\
 \frac{J}{0.604k-B}\right\}.
$$
Given **TargetConstruction**, the conclusion then holds for every admissible pair satisfying $|P|>2e^t$ or $|Q|>e^{2t}$. This uses $d\le2m$ and $\log h\le h/r+\log r$. The remaining coefficient region for that particular split is bounded and generally enormous. The field-budget restriction excludes using this argument to reduce all indices above 30 to a finite search.

Both Lean files import TargetFactors. With the [construction build](transport-review.md#reproduction) on LEAN_PATH, compile them and run

~~~sh
set -e
audit=$(mktemp -d)
for file in ResidualIntegral HeightWindow
do
  lean -o "$audit/$file.olean" "$file.lean"
done
LEAN_PATH="$audit:$LEAN_PATH" leanchecker -v ResidualIntegral HeightWindow
~~~
