# One additive jet encoder for the entire number field

[Linear algebra](AxisInterpolation.lean) · [Trace estimates](AxisBounds.lean) · [Numerical bounds](AxisScale.lean) · [Lucas specialization](AxisLucas.lean) · [Kernel replay](axis-replay.txt)

**Granville.lucasJets** supplies a single shift and a single polynomial-valued additive map for every integral label in the Lucas field. This replaces the interpolation step in [§2 of the transport draft](effective-transport.md#2-a-fixed-shift-encoding-all-labels). Write $n=[K:\mathbb Q]$, $h=\operatorname{ht}(\alpha/\beta)$, and take $s\ge10^6$. Set

$$
 D=s^2n+s+1,\qquad L=s^9(2n)^8(1+h+\log n).
$$

Under the Lucas admissibility and spanning hypotheses there exist $x,d\in\mathcal O_K$ with $d\ne0$ and log houses at most $L$, a localization $R=\mathcal O_K[1/d]$, a shift $t\in R$ with $dt=x$, and an additive map $f:\mathcal O_K\to\mathbb Z[X]$ such that

$$
 \deg f_y\le D,\qquad \|f_y\|_1\le e^{J+L},\qquad f_y(t+U)\equiv y\pmod{U^s}
$$

whenever the house of $y$ is at most $e^J$. The last identity uses the natural map into $R$. In Lean the polynomials use one variable indexed by **Fin 1**, with jets expressed by Hasse coefficients. The general [scaledJets](AxisScale.lean) result takes $F\ge1$ with $\operatorname{rootDiscr}K\le e^{4F}$ and replaces the parenthesized factor in $L$ by $F$. It works after mapping to any ring in which the integer denominator is a unit.

## Proof

1. The upstream generator and sparse jet lemmas choose an integral point $b$ and $N=ns$ monomials of degrees at most $M=s^2n+s$ whose first $s$ Taylor coefficients at $b$ distinguish all integral coefficient vectors. Select $c\in\{0,1\}$ so $b+c\ne0$. Multiplying the sparse polynomial by $X+c$ preserves this injectivity since the translated factor is a unit in $K[U]/U^s$. The extra factor permits denominator clearing at the very end.

2. Take the small rational basis of integral elements $\omega_i$ from the field spanning theorem. For each Taylor coefficient $z$ record the $n$ integers $\operatorname{Tr}(\omega_i z)$. Nondegeneracy of the trace form makes these coordinates injective. Their magnitudes are bounded by $64n\,\operatorname{rootDiscr}K$ times the house of $z$. This avoids any estimate on an integral basis.

3. The jet map in these coordinates is a square integer matrix $A$ with nonzero determinant $d$. Cramer's rule on the coordinates of $(y,0,\dots,0)$ gives a sparse polynomial $g_y$ with $(X+c)g_y$ having jet $dy$ at $b$. The coefficients of $g_y$ depend additively on $y$. For the norm bound, only the replaced column of the determinant contains $y$, so the loss in the log house of $y$ has coefficient exactly one.

4. Set $t=(b+c)/d$ and $f_y(X)=Xg_y(dX-c)$. Substitution sends the ideal $(U)^s$ into itself and transforms the jet identity into $d f_y(t+U)\equiv dy$. Cancel $d$ in the localization. The resulting polynomials have integral coefficients. In particular $y_*-y_\ell=\ell^s w$ implies $f_{y_*}-f_{y_\ell}=\ell^s f_w$ even if $\ell$ divides $d$. No reduction of the shift modulo $\ell$ is required.

5. For Lucas fields extract a basis from the spanning products $\zeta^j,\alpha\zeta^j$. The discriminant estimate applied to this basis gives $\log\operatorname{rootDiscr}K\le2(\log n+h)$. This argument does not impose an index-dependent upper bound on $h$.

## Interface with transport

The larger degree $D\le3s^2n$ must be used in the downstream node count. With $r=\lceil2Db^2\rceil$ and $\nu=\lfloor q/b\rfloor$ the previous paper estimate for $r\nu$ becomes $r\nu\le 9s^2nbq$, where $b$ here denotes the digit count. These changes fit the ample slack in the proposed construction. The exact downstream numerical and assembly implications are separate obligations. In particular this result alone does not construct **Route**.

For reproduction, in the [effective review environment](effective-review.md#reproduction) build the additional targets **OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators**, **OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization**, **OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost** and **Mathlib.NumberTheory.NumberField.Norm**. Place the compiled outputs of the height, price and Lucas checks, including **FieldBudget**, on **LEAN_PATH**. From this directory run

~~~sh
set -e
axis=$(mktemp -d)
export LEAN_PATH="$axis:$LEAN_PATH"
for name in AxisInterpolation AxisBounds AxisScale AxisLucas
do
  lean -o "$axis/$name.olean" "$name.lean"
done
leanchecker -v AxisInterpolation AxisBounds AxisScale AxisLucas
~~~
