# A second rank calculation at 36

**Proof draft for independent review.** This replaces all three rank and torsion computations in [the index-36 argument](thirty-six.md). The method also gives the [calculation at 28](descent28.md). The useful common feature is a totally real cubic field where real signs separate units modulo squares. At 36 the negative twist fails already modulo four in this field.

| Curve | Cubic root in the field | Rank | Rational torsion |
|---|---|---:|---:|
| $E_1$ | $\eta$ | 1 | trivial |
| $E_2$ | $-(\eta-1)^2$ | 1 | order 3 |
| $d=-3$ twist of $E_2$ | $3(\eta-1)^2$ | 0 | trivial |

## One field for all three cubics

Take $K=\mathbb Q(\eta)$ with $\eta^3-3\eta-1=0$. This polynomial is irreducible modulo two and has discriminant 81. The field discriminant is also 81, since a proper square quotient would give Minkowski bound less than one. Thus $\mathcal O_K=\mathbb Z[\eta]$. The Minkowski bound is exactly two, and no ideal of norm two exists because two is inert. So the class number is one. The prime three is totally ramified by the Eisenstein polynomial $X^3+3X^2-3$ of $\eta-1$.

The cubics are the right sides of
$$
 E_1:\ Y^2=x^3-3x-1,\quad
 E_2:\ Y^2=x^3+9x^2+18x+9,\quad
 E_2^{(-3)}:\ Y^2=x^3-27x^2+162x-243.
$$
Their roots $r$ in the table follow from $(\eta-1)^2(\eta+2)=3$. All generate $K$ and their polynomial discriminants are $3^4,3^6,3^{12}$ respectively.

The usual complete 2-descent injects $E(\mathbb Q)/2E(\mathbb Q)$ into $K^\times/K^{\times2}$ by $x-r$, with the identity sent to 1. See Schaefer, *2-descent on the Jacobians of hyperelliptic curves*, J. Number Theory 51 (1995), for the odd-degree descent map. For a finite point write $x=u/v^2$ in lowest terms. The norm of $u-rv^2$ is $(Yv^3)^2$. Every valuation of the element is even. Above three this follows because there is a single prime of residue degree one. At other primes the cubic root generates the integer ring locally by the discriminants. Any prime ideal divisor of $u-rv^2$ lies above a prime not dividing $v$, and fixes $r$ modulo that prime to the scalar $u/v^2$. Hence there is at most one such divisor above each prime and it has degree one.

The class number gives a unit representative. The signs of $\eta$ are $(-,-,+)$ because its roots lie in $(-2,-1),(-1,0),(1,2)$. The field is cyclic by its square discriminant. These conjugate unit signatures and that of $-1$ span all three sign bits. By the unit theorem the signature map is therefore injective on units modulo squares. In increasing order of $r$, positive norm permits only $(+,+,+)$ and $(+,-,-)$ for $x-r$. This proves rank at most one since none of the cubics has rational roots.

![Three embeddings ordered by the twist root. A rational coordinate with positive norm lies in one of two intervals.](descent36.svg)

## Eliminating the second sign on the twist

The twist root $r=9/(\eta+2)$ decreases with $\eta$, so $(+,-,-)$ is represented by $\eta$. Consequently the nontrivial class would require
$$
 u-3(\eta-1)^2v^2=\eta w^2,\qquad w\in\mathbb Z[\eta].
$$
Here $w$ is integral since its square is integral. Squaring is bijective in $\mathcal O_K/2\cong\mathbb F_8$, so the left side determines $w$ modulo two and hence $w^2$ modulo four. The following table uses $\eta^3=3\eta+1$. Each row contradicts equality of the indicated coefficient.

| $(u,v)\bmod 2$ | $w\bmod 2$ | Compare | Left mod 4 | Right mod 4 |
|---|---|---|---:|---:|
| $(1,0)$ | $1+\eta$ | $\eta^2$ | 0 | 2 |
| $(1,1)$ | $\eta+\eta^2$ | $\eta^2$ | 1 | 3 |
| $(0,1)$ | $1+\eta^2$ | $\eta$ | 2 | 0 |

This proves the twist rank is zero.

## Torsion and equality of ranks

Counts at the good primes 5 and 11 give $(7,7),(9,15),(3,9)$ respectively. For the first curve use 7 as well, giving order 11. Torsion injects at good odd primes by torsion-freeness of the kernel of reduction over $\mathbb Q_p$. Thus the respective torsion orders divide 1, 3 and 3. The tangent at $(0,3)$ on $E_2$ has slope 3, giving $2(0,3)=(0,-3)$. Thus the points $(0,\pm3)$ on $E_2$ account for all its nonidentity torsion. On the twist the three-division polynomial is
$$
 3x(x^3-36x^2+324x-972).
$$
The monic cubic has no root modulo seven, and $x=0$ would require $Y^2=-243$. Hence the twist has no rational torsion. Finally $(-1,1)$ on $E_1$ and $(-3,3)$ on $E_2$ are nontorsion, giving rank one on each.

[Lean](TwistResidues.lean) verifies the two integral twist obstructions and the absence of an integer root of the last cubic. It assumes the cubic relation, coefficient independence and the integral Kummer equation. The field, descent and group arguments above remain paper proofs. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
