# Two incompatible elliptic numerators at index 48

**Proof draft for independent review.** For coprime nonzero integers $P,Q$ suppose the roots of $X^2-PX+Q$ are distinct with nontorsion ratio. In
$$
 U_0=0,\quad U_1=1,\quad U_{i+2}=P U_{i+1}-Q U_i
$$
there is a prime outside $P^2-4Q$ dividing $U_{48}$ to odd order and dividing no earlier positive-index term. By [sampling](index-reduction.md) this gives the same conclusion at $2^a3^b$ for $a\ge4,\ b\ge1$.

The even-$Q$ case of the [earlier descent](lowpowers.md#what-goes-wrong-at-48) seems to require solving a fourth-power equation. Instead, we will put the **same rational number** on two elliptic curves as an $x$-coordinate. Each curve has rank one. A congruence of the reduced numerator is invariant under multiplication of a point, yet the two curves force opposite answers.

![The same putative coordinate would have to pass and fail the same congruence.](forty-eight.svg)

## 1. A shared coordinate

The [earlier descent](lowpowers.md) already handles odd $Q$. For even $Q$, failure gives coprime positive integers $A,B$ with $A$ odd and
$$
 C^2=A^4+8B^4,\qquad D^2=A^4+24B^4,\qquad CD=|V_4|,\quad 6\mid B,
$$
where $C,D>0$ and $V_4=\alpha^4+\beta^4$ for the two roots $\alpha,\beta$. To recall why the last divisibility holds, the coprime factors $(D\pm C)/2$ multiply to $4B^4$. Thus
$$
 D=s^4+4t^4,\quad C=|s^4-4t^4|,\quad st=B
$$
with $s,t$ positive coprime and $s$ odd. Every prime dividing $CD$ gives order eight for the reduced root ratio, hence is $\pm1\bmod8$. In particular 2 is a square there. For primes of $C$, $-8$ is also a square so they are $1\bmod8$. This gives $C\equiv1\bmod8$, forcing $t$ even. At primes of $D$, $-1$ is a square by $D=s^4+4t^4$, and $-24$ is a square by the equation for $D^2$. Thus $-3$ is a square there, so all these primes are $1\bmod3$. Now $D\equiv1\bmod3$ rules out both $s,t$ being units modulo three. This proves $6\mid B$.

The choice
$$
 x=\frac D{B^2},\qquad
 x\pm4=\frac{(s^2\pm2t^2)^2}{B^2},\qquad
 x^2-24=\frac{A^4}{B^4}
$$
gives a rational point with this $x$ on each of
$$
 E_+:\ Y^2=(x+4)(x^2-24),\qquad
 E_-:\ Y^2=(x-4)(x^2-24).
$$
The fraction for $x$ is reduced since $(D,B)=1$. From here we use only that its denominator is a square divisible by 36.

## 2. A congruence preserved under multiplication

We give the observation in the generality needed here. Let
$$
 E:\ Y^2=x^3+a x^2+b x+c
$$
have integral coefficients and nonsingular reduction away from 2 and 3. At a rational point $R$ write $x(R)=u/v^2$ in lowest terms with $v>0$, and suppose $6\mid v$. Put $e=v_3(v)$. The following test has the **same truth value** on every positive multiple of $R$:
$$
 u^2\equiv1\pmod{3^{2e}}. \tag{1}
$$
All these multiples are finite with denominators still divisible by 36.

To prove it, use the homogeneous multiplication polynomials $F_m=(\phi_m,\psi_m^2)$ for the $x$-coordinate, of degree $m^2$ in $X,Z$. We use the usual normalization of the division polynomials (Silverman, *The Arithmetic of Elliptic Curves*, Chapter III, Exercise 3.7). In this normalization
$$
 \phi_m(X,Z)=X^{m^2}+O(Z^2),\qquad
 \psi_m^2(X,Z)=m^2 X^{m^2-1} Z+O(Z^2),
$$
where $O(Z^2)$ means divisibility by $Z^2$ in the integral polynomial ring. For a short Weierstrass equation there is no term linear in $Z$ in the numerator by weight in the division-polynomial recursions. For the equation displayed here, translating the input by $a/3$ adds $m^2a/3$ to the coefficient of $X^{m^2-1}Z$ and translating the output back subtracts exactly that amount. This calculation is over the rationals, with integrality following from the original recursions.

The coordinates of $F_m(u,v^2)$ have **no common prime factor**. At 2 and 3 the numerator is a unit. At a good prime the reduced multiplication map on the $x$-line still has degree $m^2$, so the reduced homogeneous coordinates of degree $m^2$ have no common zero. This degree assertion includes inseparable multiplication, by composing the degree-$m^2$ isogeny with the degree-two $x$-map. The normalized homogeneous pair specializes to that map by the division-polynomial formulas, with monic numerator.

If $3\nmid m$ the denominator has valuation $2e$ at three. For tripling, use
$$
 \psi_3^2(X,Z)=Z\left(3X^4+4aX^3Z+6bX^2Z^2+12cXZ^3+(4ac-b^2)Z^4\right)^2.
$$
At $(u,v^2)$ the parenthesis has valuation exactly one. Thus the new exponent is $e'=e$ in the first case and $e'=e+1$ for tripling. The denominator is always divisible by four as well. Its finite valuation at three proves that these multiples are finite.

For the new reduced numerator $u'$ we have
$$
 (u')^2\equiv u^{2m^2}\pmod{3^{4e}}.
$$
If $3\nmid m$, raising a unit square to $m^2$ preserves the valuation of its difference from one. For tripling that valuation increases by two, by the elementary lifting-the-exponent formula (with infinity unchanged for an exact one). Since $4e\ge2e+2$, the congruence decides (1) at the new exponent in either case. Iterating handles every positive $m$.

In particular every rational point with $6\mid v$ is nontorsion. On a curve of rank at most one all such points have the **same** answer to (1). Indeed some nonzero multiples agree up to sign after clearing torsion, and negation preserves the coordinate.

## 3. Rank and the contradiction

Shift $X=x\pm4$ on the respective curves. They become
$$
 Y^2=X^3\mp8X^2-8X.
$$
The discriminants are supported on 2 and 3. For the rational two-isogeny descent use the notation and rank formula in [the earlier rank calculations](lowpowers.md#three-rank-calculations-by-hand). The image on either curve is contained in $\{1,-1,2,-2\}$ and contains $-2$. The class 2 would require a square
$$
 2u^4\mp8u^2v^2-4v^4,\qquad (u,v)=1.
$$
For odd $u$ this is 2 or 6 modulo eight. For even $u$ it is 12 modulo sixteen. Hence each image has size two. On the partner $Y^2=X^3\pm16X^2+96X$ the quadratic factor is positive everywhere, so the image lies in $\{1,2,3,6\}$. The product of image sizes is at most eight, and equals $4\cdot2^{\operatorname{rank}}$. Both ranks are at most one.

Now use the **original**, unshifted coordinates, since we are comparing the same fraction on two curves. The tangent rule gives
$$
 x(2(5,3))=\frac{7777}{6^2}\quad\text{on }E_+,\qquad
 x(4(-4,8))=\frac{91528321}{3420^2}\quad\text{on }E_-.
$$
On the first curve $e=1$ and $7777\equiv1\bmod9$, so (1) holds. On the second $e=2$ and $91528321\equiv4\bmod9$, so it fails even modulo nine. Therefore no reduced fraction with $6\mid v$ is shared by the two curves. This contradicts §1.

The [Lean check](Numerator48.lean) proves the invariant under a multiplier prime to three or tripling, assuming the stated congruence for the new numerator and the update for its denominator exponent. It also checks the opposite numerical verdicts. See the [verification instructions](sample-coverage.md#3-lean).

The [exact arithmetic checks](audit_forty_eight.py) verify the tangent calculations and sample the invariant. The argument depends on the earlier descent. It requires no numerical rank bound and has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
