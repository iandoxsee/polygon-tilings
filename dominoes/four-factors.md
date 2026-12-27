# Four factors at a rational domino weight

**Proposed theorem for review.** For a positive rational $x\ne1$, put $c_x(u)=\exp(\operatorname{arsinh}(x\cos\pi u))$ for rational $0<u<1/2$. If four factors $c_x(u)$, each raised to $+1$ or $-1$, multiply to one, they cancel in inverse pairs. Arguments may repeat.

This extends the [three-factor investigation](three-factors.md). The present proof is independent of the computational classification at weight one. At $x=1$ the known four-term identity of Guo and Tao prevents the same conclusion. We used Astra extensively in the argument and writing. No priority claim is intended.

~~~text
Four signed logarithms add to zero
                  |
      three pair sums give a product C
                  |
       x = a/b in lowest terms
            /             \
         b ≥ 2           integer x ≥ 2
        C = b²              C = 1
            \             /
     a nonzero integer norm is below 1
~~~

## 1. A product that stays positive under conjugation

Write $A_i=\pm2\cos(\pi u_i)$ with the chosen signs and $t_i=\operatorname{arsinh}(xA_i/2)$. Then $\sum_i t_i=0$. Assume no pair cancels, since one cancellation would give two. Write

$$
s_j=t_1+t_j,\qquad N_j=A_1 A_j-A_k A_l\qquad(j=2,3,4),
$$

where $k,l$ are the two complementary indices. Set

$$
C=-N_2 N_3 N_4,\qquad
D=(A_1^2+A_2^2-A_3^2-A_4^2)^2-4N_2^2.
$$

Both are algebraic integers. The addition formulas give
$N_j=-(4/x^2)\sinh s_k\,\sinh s_l$, with $k,l$ the other two indices among $2,3,4$. Thus

$$
C=\left(\frac{8}{x^3}\prod_{j=2}^4\sinh s_j\right)^2>0,
\qquad D=x^2 C.
$$

For the second equality put $T=2\cosh s_2$. Then $T^2-4=x^2(A_1^2+A_2^2+A_1A_2 T)$ and likewise for the complementary pair. Subtract to obtain $N_2 T=A_3^2+A_4^2-A_1^2-A_2^2$. Substitute and multiply by $N_2^2$.

These formulas have the same interpretation at **every** embedding. Extend the embedding to include $e^{t_i}$. Its image $w_i$ is real, since $w_i-w_i^{-1}=x\sigma(A_i)$ and the cosine conjugates are real. The product of the $w_i$ is one. Use $\log|w_i|$ as the new $t_i$ and $\operatorname{sgn}(w_i)\sigma(A_i)$ as the new $A_i$. The four sign changes have product one, so the changed $C$ is exactly $\sigma(C)$. No cancellation appears since $\sigma(C)\ne0$. All $|A_i|$ are strictly between zero and two.

Write $x=a/b$ in lowest positive terms. Since $b^2D=a^2C$, Bézout gives integrality of $C/b^2$.

## 2. A short interval

Put $T_0=\operatorname{arsinh} x$. We have
$\sum_{j=2}^4 |s_j|=2\max_i |t_i|<2T_0$.
Indeed the four $2t_i$ and their negatives give all eight signed sums of the $s_j$. By concavity of $\log\sinh$ on positive arguments,

$$
0<C<\left(\frac{2\sinh(2T_0/3)}{\sinh T_0}\right)^6<(4/3)^6.
$$

If $b\ge2$ this puts $C/b^2$ strictly between zero and two at every embedding. The norm of $C/b^2-1$ forces $C=b^2$.

For integral $x\ge2$, the ratio $\sinh(2T/3)/\sinh T$ decreases for $T>0$, since $z\coth z$ increases there. At $x=2$ one has $T_0=3\operatorname{arsinh}(1/2)$, giving the upper bound $(\sqrt5/2)^6=125/64<2$. The same norm argument gives $C=1$.

## 3. A second norm gives the contradiction

We now show $|A_1 A_2 A_3 A_4|<1$ at every embedding. If one logarithm balances three of the other sign, superadditivity of $\sinh$ on positive arguments shows that the largest absolute $A_i$ exceeds the sum of the other three. Thus the product is below $16/27$ by arithmetic and geometric means.

Otherwise the positive magnitudes satisfy $M+h=B+E$ with $M$ largest and $h$ smallest. Put $z=\sinh h/x\in(0,1)$. The absolute pair sums are $M+h,M-B,M-E$ in some order. The last two sum to $M-h$. Concavity again gives

$$
\begin{aligned}
\sqrt C
&\le\frac8{x^3}\sinh(T_0+h)\sinh^2((T_0-h)/2)\\
&=\frac{4(1-z)(1-z^2)}
{\sqrt{1+x^2}+\sqrt{1+x^2z^2}} .
\end{aligned}
$$

Here we first maximize the product of the last two hyperbolic sines for fixed sum and then increase $M$ to $T_0$. The right side is below two, so this case is impossible when $b\ge2$. For integral $x\ge2$ the left side is one. The right side decreases with both $x$ and $z$ and at $x=2,z=1/6$ it is already below one. Hence $z<1/6$.

The smallest absolute $A_i$ is $2z$, the largest is below two, and the middle two have product at most

$$
\frac4{x^2}\sinh^2((T_0+h)/2)
=\frac2{x^2}\left(\sqrt{(1+x^2)(1+x^2z^2)}+x^2 z-1\right)
\le (1+z)^2
$$

by the arithmetic and geometric mean inequality. Thus the whole product is below $4(1/6)(7/6)^2=49/54$. This finishes both cases. The nonzero algebraic integer $A_1 A_2 A_3 A_4$ cannot have absolute norm below one, proving the claim.

## Scope

Together with the three-factor result, any coincidence between two different subset products of distinct modes at a rational weight other than one must involve at least five modes after common factors are removed. No restriction on the width enters these two proofs. The question for arbitrarily many factors remains open in this work.
