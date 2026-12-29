# From local bounds to the global height inequality in Lean

**Update.** The [complete theorem](gap-theorem.md) discharges the remaining inputs described in this intermediate step.

A square root may agree with one choice of sign at some places of a number field and the opposite sign at others. If no subset carries exactly half of the weight, one global sign must agree on more than half of it. The point of the [height proof](height-gap.md) is to make that excess pay for an approximation.

![For z equal to 3/32 the real place contributes 3.415 bits below one and the place at 3 contributes 1.585.](gap-lean.svg)

**What is proved.** In [GapMain.lean](GapMain.lean), `FirstPrimes.HeightGap.height_gap` proves, for any nonzero $z$ in a number field, integer $d\ge2$ and real $C,\rho\ge0$,
$$
 \text{local bounds at positive gap}\quad\Longrightarrow\quad
 H\eta^2\le d\big(3(1+C)+\rho\big).
$$
Here $H$ and $\eta$ are defined from $z$ itself. Setting $C=\rho=0$ gives the constant $3$ for the cyclotomic application. The separate theorem `linear` handles the degree-one local estimate. This is a conditional formalization. Constructing the approximation from the polynomial, proving the local bounds and applying the result to a Lucas sequence remain separate obligations.

## The local hypotheses

Let $\lambda_v(x)$ denote the base-two log of the absolute value of $x\ne0$ at $v$, using the squared modulus at complex places, divided by $[K:\mathbb Q]$. Set
$$
 u_v=\max(\lambda_v(z),0),\quad w_v=\max(-\lambda_v(z),0),\quad
 H=\sum_v u_v.
$$
Write $a_v$ for the archimedean multiplicity divided by the field degree, zero at finite places. Then $\sum a_v=1$. Let $\eta$ be the minimum of $|(\sum_{v\in S} w_v)/H-1/2|$ over subsets of the places when $H>0$. In Lean we include all infinite places and the finitely many finite places at which $z$ is not a unit. Adding or deleting zero weights has no effect.

For positive $\eta$ use the exact values $r,s,L,E,J$ from [§§2–3](height-gap.md#2-building-the-approximation), including the ceiling in $r$. The predicate `LocalBounds` asks for nonzero $q,b$ in the field, two values $Z_\sigma$ and a local assignment $\tau_v$ of signs. For each sign $\sigma$ it requires the applicable inequality at every place.

* If $Z_\sigma\ne0$, require
$$
 \lambda_v(Z_\sigma)\le E a_v+(r+d/2)u_v
 -s\, [\tau_v=\sigma] w_v -(r-d+1)\lambda_v(q).
$$
* If $Z_\sigma=0$, require
$$
 u_v\le J a_v-\lambda_v(b).
$$

In the intended application $q=4|F(0)|$, $Z_\sigma=cA(z)-\sigma yB(z)$, and $b$ is the leading coefficient of $F(0)A^2-FB^2$. The $q$ term is used at every finite place, a harmless relaxation at nonmatching places since $q$ is integral. Its compensation at infinity is already in $E$. This is why summing the displayed inequalities leaves no denominator term.

## What the checker does

1. [GapPlaces.lean](GapPlaces.lean) starts with Mathlib's `NumberField.prod_abs_eq_one`. It proves $\sum_v\lambda_v(x)=0$ for $x\ne0$ and $\sum_v w_v=H$, selects the heavier sign and sums over the union of the necessary supports. It obtains either $H(s\eta-d+1/2)\le E$ or $H\le J$.
2. [GapConstants.lean](GapConstants.lean) checks both bounds by polynomial identities. For instance $s^2\eta^2\le2d^2(s\eta-d+1/2)$ follows by expanding $(s\eta-d)(2d^2-d-s\eta)\ge0$. Other inequalities use nonnegative coefficients in $d-2$ and $s-2d$, or the corresponding changes for the second branch.
3. [GapMain.lean](GapMain.lean) verifies the actual minimum, the ceiling choice of $r$, the logarithmic bound on $r+1$ and the exceptional rounding case $d=2$, where $s-2$ is three or at least five. Zero height or zero gap gives the target directly.

Run the [rebuild script](verify_gap.sh) from this directory with the adjacent Lean project available.

```sh
bash verify_gap.sh | diff - gap-lean.txt
```

The [output](gap-lean.txt) records Lean 4.24.0 and [ten axiom inspections](GapChecks.lean) using only the standard `propext`, `Classical.choice` and `Quot.sound`. The version banner may vary by platform.

Ian Doxsee used Astra 6.3 extensively in the research. ChatGPT and Codex assisted with the mathematics, formalization and checks. No priority claim is made.
