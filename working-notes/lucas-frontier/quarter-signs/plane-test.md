# A test the genus obstruction cannot pass

[Two-direction condition](genus-anchor.md) · [Earlier second-point calculation at 607](twist-exclusion.md) · [Arithmetic descent](inertia-reduction.md)

Let $n>30$ be squarefree with at least two odd prime factors, $G_n(z)$ the monic real cyclotomic polynomial of degree $d=\varphi(n)/2$, $C:y^2=G_n(z)$ and $g=d/2-1$. For the Jacobian $J$ write
$$
 V=\operatorname{span}_{\mathbb Q_2}\log J(\mathbb Q),\quad
 \bar L=(V\cap\mathbb Z_2^g)\bmod 2
$$
using differentials $z^j dz/(2y)$ for $0\le j<g$. At a finite center $\pm2$ translating the basis has no effect modulo two.

**Two directions are already present without a Lucas exception.** The point at $-2$ and the point at $2$, with ordinates 1, give the direction $e_0$ by the expansion in [the earlier note §2](genus-anchor.md). The difference of the two points at infinity gives $e_{g-1}$. Indeed in $t=1/z$ the reversed polynomial $F=t^dG_n(1/t)$ has linear term $-\mu(n)t$ by summing the primitive roots, with $\mu(n)=\pm1$. The section $v=yt^{d/2}=1$ is smooth at two with parameter $u=v-1$. Its opposite has $u=-2$. The reversed differentials are $-t^jdu/F'(t)$. Thus the difference of the two points lies in the first formal neighborhood with leading vector $e_{g-1}$ after taking the logarithm and dividing by two. This uses the integral formal Picard chart in [orbit descent §4](orbit-descent.md).

At $n=42$ the polynomial is
$$
 G_{42}(z)=z^6+z^5-6z^4-6z^3+8z^2+8z+1.
$$
Here $g=2$, so these two known directions already give the entire space. The two-plane condition proposed for even $P$ holds automatically. The abscissae $-2,2,\infty$ would require respectively $P=0$, zero discriminant or $Q=0$. This disproves universal exclusion of that plane. It gives no Lucas exception. More generally, a rank bound below two cannot work anywhere in this family.

## A strengthened condition for both even-coefficient rows

Suppose the correction is 1. Absence of a witness forces $Q^dG_n(z)=\pm Y^2$ for $z=P^2/Q-2$ by the [exact criterion](squarefree-frontier.md).

* **Even $P$.** By [the finite-center calculation](genus-anchor.md), $\bar L$ must contain $e_0,e_1$. It also contains $e_{g-1}$ as above.
* **$4\mid Q$.** Then $t=1/z$ has $m=v_2(Q)\ge2$. As $d$ is even, $F(t)$ is a signed square. Its congruence to 1 modulo four forces the positive sign. At $m=2$ its residue is 5 modulo eight, impossible. At $m\ge3$ the logarithm of the candidate relative to the positive infinity, scaled by $2^{-(m-2)}$, has leading direction $e_{g-1}$ after division by two. The next direction is $e_{g-2}$ up to a multiple of $e_{g-1}$. In detail, write $t=2^m b$, $S_0=\mu(n)$, $e=e_{g-1}$ and $e'=e_{g-2}$. Choose the analytic branch by sign and let $W$ denote the scaled logarithm, $D$ the logarithm of the opposite infinity minus the positive one. By the two integrations of [orbit descent §6](orbit-descent.md), depending only on the linear term and integral coefficients,
$$
 W\equiv(-2b-4[m=3]S_0 b^2)e,\qquad
 D\equiv-2e/S_0-4e'/(3S_0^2)\pmod8 .
$$
Thus $(W-D)/4$ is integral with penultimate coefficient odd and earlier coefficients even. This proves the assertion in the saturated space, without any global divisibility assumption. The two finite points still supply $e_0$.

For $g\ge3$ either condition forces rank at least **three**. The two tests require different planes when $g>3$. At any genus the actual restriction concerns the indicated directions, so sufficiently precise annihilating differentials could work even at larger ranks. We do not have a uniform upper constraint excluding them. This argument does not treat all twists or both coefficients odd.

The same idea of subtracting a known divisor to expose a derivative already appears in the [607 proof](twist-exclusion.md). The useful distinction in the new applications is between directions in the span of rational points and actual global divisibility with constrained square classes. The latter imposes arithmetic conditions which the span alone forgets.
