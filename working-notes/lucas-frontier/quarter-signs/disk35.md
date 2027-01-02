# One global test on the exact curve, and a case that breaks it

[Research audit](reset35.md) · [Earlier planes at two](plane-test.md) · [Integral Picard neighborhoods](automatic-samples.md) · [Lean algebra](Disk35.lean)

**Status.** The reduction to rational points is exact. The logarithm test below is sufficient for excluding points in a residue disc. We have no general proof of its global hypothesis. It already fails as a blanket criterion at index 42. It must not be included in a census of solved indices.

## Keep the exact denominator

Use $F_n(A,B)=\prod_i(A-s_iB)$ as in [the six-factor construction](balance35.md), $d=\varphi(n)/2$, $e=d\bmod2$, $g=\lfloor(d-1)/2\rfloor$. For $n>30$, $g\ge2$. The [exact layer theorem](audit27.md) and [single correction](squarefree-frontier.md) give the following formulation. Let $c$ range over $\pm1$ and $\pm\ell$ for primes $\ell\mid n$. Consider the curves
$$
              C_c:\qquad cY^2=H(x),\qquad H(x)=x^e F_n(x,1).
$$
All have degree $2g+2$ on the right and simple roots. There is an exception at $n$ **if and only if** one of these curves contains a rational point with finite $x$ outside $0,1,2,3,4$ whose reduced numerator is a square up to sign.

Indeed take $x=P^2/Q$. At a failure $F_n(P^2,Q)=c m^2$, and $Y=P^e m/Q^{(d+e)/2}$. Conversely write $x=u/v$ in lowest terms with $v>0$, choose $P=\sqrt{|u|}$ and $Q=\operatorname{sign}(u)v$. Recover $F_n(P^2,Q)=c(YQ^{(d+e)/2}/P^e)^2$. The rational square root in parentheses is integral since $c$ is squarefree up to sign. By [Audit27](Audit27.lean) an index prime in the last layer occurs to exponent one. Thus the correction is precisely $|c|$. The excluded abscissae encode zero coefficients, a repeated root or torsion, or cannot have square numerator. The reconstructed coefficients meet [admissibility](Admissible27.lean).

For a prime index $p$ the signed factor is $U_p$ itself. On the uncorrected positive branch, for example, one can start with just $C_1$. A proof there would leave the other signs, the correction and the composite indices open.

## Why three gives one small list

Assume $n/3^{v_3(n)}>4$. This includes **every squarefree $n>30$**. At any place above 3 the primitive label retains order $n/3^{v_3(n)}$. If its trace were in $\mathbb F_3$ then cubing would preserve or invert it, giving order dividing 2 or 4. Thus $F_n(x,1)$ is nonzero modulo three at every finite rational residue. At infinity the leading coefficient is one. In particular $3\nmid F_n(P^2,Q)$, so we need only $3\nmid c$.

Use the four residues $0,1,2,\infty$ for $x$. Each occupied nonbranch residue has two opposite sheets. Each sheet has a known **local** point above the indicated integer or infinity by Hensel lifting. A double entry means two abscissae on that same sheet.

| Residue | Reference abscissae | Local parameter |
|---|---|---|
| $0$, $e=0$ | $0,3$ | $x$ |
| $0$, $e=1$ | $0$ (branch) | $Y$ |
| $1$ | $1,4$ | $x-1$ |
| $2$ | $2$ | $x-2$ |
| $\infty$ | $\infty$ | $1/x$ |

At a nonbranch finite residue $a$, skip the residue if $H(a)/c$ is nonsquare modulo three. At infinity use $1/c$. At the branch, the derivative of $H$ is a unit. The two abscissae of a double entry are exactly three apart, and both are inadmissible. Local anchors need not be rational over $\mathbb Q$.

## The one global input

Let $J$ be the Jacobian, $\iota$ the hyperelliptic involution, and
$$
           L(T)=\tfrac12\log_J[T-\iota T]\in\mathbb Q_3^g
$$
in the coordinates of the differentials $x^j dx/(2cY)$, $0\le j<g$. Work on **one sheet of one residue at a time**. Let $W$ be the $\mathbb Q_3$-span of $\log_J J(\mathbb Q)$ and the vectors $L(T)$ for the local anchors of this sheet only. Put
$$
               W_0=(W\cap\mathbb Z_3^g)\bmod3 .
$$
Saturate before reducing. Reducing the logs of selected generators without saturation could give a false exclusion. Adding local anchors is safe even when they are not rational. A proven upper space for $W$ works too.

Write the vector of the above differentials in the indicated parameter $u$ as $(V_0+V_1u+V_2u^2+\cdots)du$ with $V_i\in\mathbb Z_3^g$. The following tests exclude **all** extra rational points on the sheet, hence in particular every admissible square:

* **One anchor.** It suffices that $\bar V_0\notin W_0$.
* **Two anchors.** It suffices that
$$
                 \bar V_1\notin W_0+\mathbb F_3\bar V_2 .
$$
Equivalently seek a linear functional annihilating $W_0$ and $\bar V_2$ but nonzero on $\bar V_1$. This single functional addresses every possible depth and both anchors. Opposite sheets give the same tests by negating the logarithms.

These tests concern actual arithmetic in a global group. A dimension estimate for that group alone need not give the indicated separation.

## Verification of the reduction

On a sheet with parameter $u\in3\mathbb Z_3$ we have
$$
                 L(T_u)-L(T_0)=\sum_{j\ge0}V_j\,u^{j+1}/(j+1).
$$
The factor $1/2$ in $L$ cancels the factor two from subtracting the involution. At finite nonbranch centers this is the usual implicit-function expansion with unit derivative $2cY$. At infinity reverse the polynomial and differential order, using $Y/x^{g+1}$. At the branch, $dx/(2cY)=dY/H'(x)$. Thus $V_0$ is nonzero in all cases.

This identity only uses smooth residue discs. In particular, when $3\mid n$ one should not assume good reduction of the Jacobian. To justify termwise integration here one can use the proper flat double-cover model over $\mathbb Z_3$ defined by the two polynomial charts, gluing with $Y/x^{g+1}$. Its direct image of the structure sheaf is $\mathcal O\oplus\mathcal O(-g-1)$, so the constants commute with base change and $H^1$ is free of rank $g$. The formal Picard group at the identity is smooth by vanishing of $H^2$ for curves. A difference of two sections reducing to the same smooth point maps into that formal group by its difference of Cartier divisors. The formal logarithm agrees on the generic fiber with the abelian logarithm near zero, and on the whole first neighborhood by multiplication by powers of three. Its pullback is the displayed primitive with zero constant term, convergent throughout $3\mathbb Z_3$ by integrality of the differential coefficients. This is the formal-neighborhood argument used [earlier at two](automatic-samples.md), now at odd residue characteristic.

For one anchor, divide the displayed expression by $u\ne0$ and reduce. All terms with $j\ge1$ vanish since $j-v_3(j+1)\ge1$. An extra rational point would give $\bar V_0\in W_0$.

For two anchors, let $B(u)=(L(T_u)-L(T_0))/u$. The known point at $u=3$ gives $\bar V_0\in W_0$ already. If there is an extra rational point with $u=3s\ne0,3$, then
$$
             \frac{B(u)-B(3)}{u-3}
           \equiv V_1/2+(s+1)V_2 \pmod3 .
$$
The left side belongs to $W$. Terms with $j\ge3$ disappear since $(u^j-3^j)/(u-3)$ is divisible by $3^{j-1}$ and $j-1-v_3(j+1)\ge1$. The cubic term in the integrated series **survives**. Dropping it would give an invalid test. This computation works even if $u$ is arbitrarily close to either anchor.

The term $\bar V_2$ is a genuine extra direction in genus at least three. In translated coordinates the first three vectors have triangular form $(a,0,0,\ldots),(b,a,0,\ldots),(c',b,a,0,\ldots)$ with $a$ a unit. Thus the leading direction of the difference of the two anchors alone does not force failure of the test once $g\ge3$. This independence argument gives no control of their absolute logarithms. The same statement can be made including the first directions from both double discs when $g\ge4$: evaluation, first and second Taylor coefficients at one center together with evaluation at a different center are independent on polynomials of degree below $g$ by interpolation. This does **not** evaluate the full global space.

## A falsification before any large computation

For $n=42,c=1$, the [earlier trace equation](plane-test.md) gives
$$
 F_{42}(x,1)=G_{42}(x-2),\qquad
 G_{42}(z)=z^6+z^5-6z^4-6z^3+8z^2+8z+1 .
$$
The values at $x=0,1,3,4$ are $1,1,7,1$ respectively. On the zero sheet the two local anchors therefore supply the direction $(1,0)$ as above. The points at 1 and 4 with ordinate one are rational and on the same sheet as each other, so the **global** logarithm span supplies $(1,1)$. Hence $W_0=\mathbb F_3^2$ on the zero sheet even without any extra point. This disproves automatic success at every genus. It says nothing against the Lucas conjecture at 42.

The argument leaves a precise decision for a future proof. A bound on the global logarithm image that separates the listed directions would settle the corresponding discs. If a direction is already generated by known points, the mod-three test cannot exclude that disc. One would need deeper arithmetic there. [Disk35.lean](Disk35.lean) verifies the homogenization identities, the cubic contribution, triangular independence and the dual implication. The rational-point equivalence, Picard analysis and application to the specific Jacobians are on paper.
