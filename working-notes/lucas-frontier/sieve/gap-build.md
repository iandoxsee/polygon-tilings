# From one finite coefficient estimate to the height bound

The [paper draft](height-gap.md) needs two polynomials $A,B$ that do three things at once. Their coefficients must stay small, their rescalings must remain integral, and $A$ must agree with $B\sqrt{F/m}$ to high order. The way to get all three is to let two different coefficient lists produce the same unwanted high coefficients, then subtract them.

![When d is two and the gap is a half, 11,050 lists compete for at most 2,049 possible records.](gap-build.svg)

The Lean theorem [`factor_gap`](GapFactors.lean) now reduces the degree $d\ge2$ argument to **one finite quadratic estimate** in addition to the polynomial and square hypotheses. The [final theorem](gap-theorem.md) proves that estimate, `EnergyInput`, and removes it from the hypotheses. The previous [global bound](gap-lean.md) and [finite-place and exact branches](gap-branch.md) are used throughout.

## Exact statement

Let $K$ be any number field, $z\in K^\times$, $c,y\in K$. Suppose $F\in\mathbb Z[X]$ has degree at most $d\ge2$, has a root of odd multiplicity in $\mathbb C$ and satisfies

$$
 F(0)=m=c^2,\quad F(z)=y^2,\quad
 F(X)=m\prod_{i=1}^d(1-u_iX),\quad
 |m|=2^{2C},\quad |u_i|\le 2^\rho=R,
$$

with $C,\rho\ge0$. The displayed factorization is an input identity over $\mathbb C$, including multiplicities. Use $H,\eta$ from [the height definition](gap-lean.md). For positive $\eta$ use the paper's exact ceiling for $r$ and set $h=r-d$, $s=r+h+1$, $q=4m$, $L=\log_2(r+1)$ and

$$
 M=2^\ell,\qquad
 \ell=\frac{(1+C+\rho/2)(r(r+1)+h(h+1))+h(2+L/2+d/2)}{d+1}.
$$

Let $G_s$ be the [integral square root approximation](gap-branch.md) to $\sqrt{F(qT)/m}$. Write $X_i=M(|q|R)^{i-r}$. The remaining hypothesis, required only at positive gap and this choice of $r$, is

$$
 \sum_{i=0}^{s-1}\left(\frac{|[T^i] (G_sV)|}{X_i}\right)^2\le 2^d(r+1)
 \quad\text{for every }V\in\mathbb Z[T],\quad
 \deg V\le r,\quad |[T^i]V|\le X_i\ (0\le i\le r).
$$

Under these assumptions Lean gives $H\eta^2\le d(3(1+C)+\rho)$. For the unit-circle case $m=1$ one may take $C=\rho=0$. The theorem does not itself identify the Lucas indices for which this excludes a square.

## What is checked

1. **Counting.** Choose $V_i$ in $[0,X_i]\cap\mathbb Z$ and record the $h$ coefficients of $G_sV$ in degrees $r+1,\ldots,r+h$. The estimate bounds the $j$th recorded coefficient by $Y_j=X_{r+j}2^{d/2}\sqrt{r+1}$. There are at most $\prod_{j=1}^h4Y_j=\prod_{i=0}^r X_i$ possible records. The number of inputs is strictly larger because $\lfloor X_i\rfloor+1>X_i$. [GapCount.lean](GapCount.lean) handles the integer boxes, products and exact exponents. [GapRecord.lean](GapRecord.lean) obtains a nonzero difference $V$ with all recorded coefficients zero.
2. **Construction.** Truncate $G_sV$ through degree $r$ to get $U$. The zero record gives $T^s\mid U-G_sV$. Define $A(qT)=q^rU$ and $B(qT)=q^rV$. [GapScale.lean](GapScale.lean) and [GapBuild.lean](GapBuild.lean) prove integrality, the degree bounds, $B\ne0$ and both weighted one-norm bounds using Cauchy–Schwarz.
3. **Infinite places.** [GapArch.lean](GapArch.lean) proves the ordinary bound everywhere and the sharper matching bound outside the open disk $|x|<1/R$. Inside it, [GapFactors.lean](GapFactors.lean) constructs $f(x)=\prod_i(1-u_ix)^{1/2}$ from the principal square roots. Each argument has positive real part inside and nonnegative real part on the boundary. Continuity there includes zero. The file also proves the weighted coefficient bound for $F$.
4. **Vanishing at zero.** The polynomial congruence gives $A-Bf=x^s H(x)$ locally. To justify replacing $G_s(x/q)$ by $f(x)$, factor their difference of squares and divide by their sum, which equals two at zero. [GapSchwarz.lean](GapSchwarz.lean) constructs the differentiable quotient and applies Mathlib's maximum modulus principle. [GapAnalytic.lean](GapAnalytic.lean) gives the inside estimate and [GapReduction.lean](GapReduction.lean) combines the inputs with the earlier work.

## A collision one can check by hand

Take $F=1+X+X^2$ and $\eta=1/2$. Then $C=\rho=0$, $r=3$, $h=1$, $s=5$, $M=64$. The first five coefficients of $G_5$ are $1,2,6,-12,6$, as one checks by squaring modulo $T^5$. The lists corresponding to $T^2$ and $3T^3$ both record six in degree four. Their difference gives
$$
 V=T^2-3T^3,\qquad G_5V\equiv T^2-T^3\pmod{T^5},
 \qquad A=4X^2-X^3,\quad B=4X^2-3X^3 .
$$
The illustration counts possible inputs and uses the general *upper bound* on records. It does not assert that all those records occur.

## From the intermediate estimate to the full theorem

The analytic route to `EnergyInput` is equation (3) in the draft. The coefficients through $s-1$ of $G_s(T)V(T)$ agree with those of $f(qT)V(T)$ because the roots agree at zero and their squares agree to the required order. On circles of radius tending up to $1/(|q|R)$ the multiplier $f(qT)$ is bounded by $2^{d/2}$. Parseval or Bessel on the first $s$ coefficients gives the displayed estimate. The [final Lean files](gap-theorem.md) establish this link.

With all three batches in the sieve directory, [rebuild](verify_gap_build.sh) against the adjacent Lean project.

```sh
bash verify_gap_build.sh | diff - gap-build.txt
```

The [log](gap-build.txt) records [axiom inspections](GapBuildChecks.lean). The platform in the version banner may differ. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, Lean formalization and checks. Independent review of the mathematical statements is welcome.
