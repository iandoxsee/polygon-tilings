# Square values over number fields, the complete height inequality in Lean

Suppose $F(z)$ is a square and $F(0)$ is another nonzero square in the **same** number field. At the places where $z$ is small, the two square roots can be compared. The signs need not agree. If no way of assigning signs can split the logarithmic weight evenly, one sign must match often enough to bound the height of $z$.

[GapTheorem.lean](GapTheorem.lean) proves both inequalities in the [height draft](height-gap.md), including the degree-one case. It discharges the finite estimate that [the construction](gap-build.md) used as an input. The polynomial theorem is separate from any claim that all Lucas indices yield an adequate gap.

## Statement and conventions

Let $z\ne0$ be in a number field $K$. Use the usual real modulus, squared complex modulus and $(N\mathfrak p)^{-\operatorname{ord}_{\mathfrak p}}$ at finite places. Put $\lambda_v=\log_2|z|_v/[K:\mathbb Q]$. The height and the gap are
$$
 H=\sum_v\max(\lambda_v,0),\qquad
 \eta=\min_S \left|\frac{\sum_{v\in S}\max(-\lambda_v,0)}{H}-\frac12\right|
$$
when $H>0$. The minimum may use just the places with negative $\lambda_v$. Adding or removing zeros does not change it. The zero-height case is automatic. For $H=0$ Lean's division convention makes $\eta=1/2$. The height is absolute, but the gap can change on extending $K$.

For $F\in\mathbb Z[X]$ of degree $d\ge1$ assume some complex root has odd multiplicity. Write $m=F(0)$ and suppose $c^2=m$ and $y^2=F(z)$ in $K$. Choose $C,\rho\ge0$ with $|m|=2^{2C}$ and $\|x^{-1}\|\le 2^\rho$ at every complex root $x$ of $F$. In particular $m\ne0$. Then `square_height` proves
$$
 H\eta^2\le d\big(3(1+C)+\rho\big).
$$
For $m=1$ with all roots on the unit circle, `unit_circle_height` gives $H\eta^2\le3d$. The contrapositive `unit_circle_nonsquare` takes a **strict** inequality $3d<H\eta^2$ and concludes that $F(z)$ is not a square in $K$.

[GapRoots.lean](GapRoots.lean) obtains the factorization $F=m\prod(1-u_iX)$ directly from the roots over $\mathbb C$, including repetitions. No ordering, analytic estimates, auxiliary polynomials or assignment of signs are additional assumptions of these final theorems.

## How the last estimate works

![On the unit circle the average squared modulus of 2 + X + 2X² is 9. Removing the first two coefficients takes away 4 and 1.](gap-theorem.svg)

Write $\mathcal M_a(g)$ for the average of $|g|^2$ over $|X|=a>0$. For any $g$ holomorphic in the disk and continuous up to its boundary,
$$
 \mathcal M_a(c+Xg)=|c|^2+a^2\mathcal M_a(g).
$$
The mixed term is twice the real part of the average of $Xg(X)\overline c$. This analytic function vanishes at the center, so its average is zero by the mean value property. This is the only orthogonality calculation needed. If $g=P+X^sH$ with $P$ a polynomial and $H$ regular on the disk in the same sense, removing one coefficient at a time gives
$$
 \sum_{i<s}|[X^i]P|^2 a^{2i}\le\mathcal M_a(g).
$$
The omitted last term is nonnegative. For a polynomial of degree below $s$ the formula is exact when $H=0$. [GapMean.lean](GapMean.lean) and [GapBessel.lean](GapBessel.lean) establish these steps directly.

For the application take $q=4m$, $R=2^\rho$, $a=(|q|R)^{-1}$ and the [integral polynomial](gap-branch.md) $G_s$. The branch $f(X)=\prod_i(1-u_iX)^{1/2}$ is holomorphic on $|X|<1/R$ and continuous on the closed disk. Each factor uses the principal square root. Up to the boundary the arguments have nonnegative real part, including possible zeros.

The difference $G_s(T)^2-f(qT)^2$ is divisible by $T^s$ as an analytic function. Near zero, dividing by $G_s(T)+f(qT)$ is safe because the denominator equals two there. This constructs the removable value of the quotient by $T^s$ at zero. Away from zero use the quotient itself. Applied to $g(T)=f(qT)V(T)$, [GapQuot.lean](GapQuot.lean) thus permits $P=G_sV$ in the preceding estimate. On the boundary $|f(qT)|^2\le2^d$. For $\deg V\le r$ we obtain
$$
 \sum_{i<s}|[T^i] (G_sV)|^2a^{2i}
 \le 2^d\sum_{i=0}^r|[T^i]V|^2a^{2i}.
$$
[GapEnergy.lean](GapEnergy.lean) rescales this to the exact finite inequality in the [coefficient construction](gap-build.md). The remaining modules build the approximation, bound the error at every place, treat a vanishing error by an integer polynomial relation, and use the [product formula and numerical estimates](gap-lean.md).

## How to check

From this directory, with the adjacent Lean project and its dependencies available, run the [complete rebuild script](verify_gap_theorem.sh).

```sh
bash verify_gap_theorem.sh | diff - gap-theorem.txt
```

The [recorded output](gap-theorem.txt) includes the [axiom checks and final types](GapTheoremChecks.lean). The version banner may differ across platforms. Standard axioms are `propext`, `Classical.choice` and `Quot.sound`. A rebuild verifies the Lean statements. Their interpretation in a particular Lucas problem, including identification of $H,\eta$ and the relevant normalized polynomial, needs a separate argument.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and testing. This note makes no claim of priority.
