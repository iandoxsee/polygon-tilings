# The negative square at index 32

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers whose polynomial $X^2-PX+Q$ has distinct roots $\alpha,\beta$ of nontorsion ratio. In
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j
$$
there is a prime outside $P^2-4Q$ dividing $U_{32}$ to odd order and dividing no earlier positive-index term. By [sampling](index-reduction.md) this would give the conclusion at every $2^a$ with $a\ge5$.

The [quartic calculation](../../quartic/paper.md) handles index 16 with real roots. Sampling twice gives index 32, but for complex roots the factor can be **negative**. We determine the square classes over the quartic field before applying elliptic Chabauty. The new twist leaves two possible residues modulo 25. Sampling itself supplies an extra condition that excludes one of them.

![How the negative-square condition eliminates a remaining residue.](thirty-two.svg)

## 1. Normalizing the four factors

For even $Q$ use the [elementary rank-zero descent](lowpowers.md#what-goes-wrong-at-32). Assume $Q$ odd. Put
$$
 H=P^2-2Q,\qquad R=Q^2,\qquad x=-R/H^2.
$$
Here $H=\alpha^2+\beta^2\ne0$. The slope $x$ is the negative of a rational square.

Write $K=\mathbb Q(u)$ for $u=\zeta_{16}+\zeta_{16}^{-1}$, satisfying $u^4-4u^2+2=0$. For each conjugate $\xi$ of $u$ put
$$
 B_\xi=H^2-R(2+\xi),\qquad \theta=(2+\xi)^{-1}.
$$
Then $\theta B_\xi=H^2(x+\theta)$. The product of the four $B_\xi$ is $\Phi_{16}(\alpha^2,\beta^2)=\Phi_{32}(\alpha,\beta)$. Every odd prime in this integer gives exact order 32 for the reduced root ratio, since $\gcd(P,Q)=1$ and the prime does not divide 32. It therefore gives a first appearance away from the discriminant with its full valuation. If a witness is missing, all odd valuations of the product are even. This holds also for the valuations of each $B_\xi$ at odd places of $K$. Indeed a prime dividing $B_\xi$ avoids $R$, so the residue of the integral generator $\xi$ is determined in the prime field. Hence there is only one such prime ideal above a given odd rational prime and it has degree one.

We use the same reciprocity argument as [the base-two calculation](two-base.md). The class number of $K$ is one and the unit signature dimension is four, both checked in [the descent script](thirty-two.gp). Consequently any $D\in K^\times$ with even valuations away from two and $D\equiv1\bmod4$ at two is a square. In fact pair $D$ with every unit under quadratic Hilbert reciprocity. Odd finite symbols are trivial. At two the polynomial $X^2-X+(1-D)/4$ has unit discriminant, so adjoining $\sqrt D$ is split or unramified, and units are norms. Thus the signs of $D$ are orthogonal to all unit signatures and $D$ is totally positive. Its ideal is square, and after removing the square of a generator, a totally positive unit remains. Full signature dimension and the unit theorem make that unit a square.

* For even $P$, $H\equiv2\bmod4$. Use $D=B_\xi/(2-\xi)$. Indeed $D=R+(H^2-4R)/(2-\xi)$, with $R\equiv1\bmod8$ and $16\mid H^2-4R$. The factor $2-\xi$ has norm two and dyadic valuation $1/4$ in the normalization $v(2)=1$. Thus $D$ is a square. Also $(2-\xi)/(2+\xi)$ is a square in $K$, since $4-\xi^2$ is the square of a conjugate of $u$. We conclude that $x+\theta$ is square for every $\theta$.
* For odd $P$, $H$ is odd. Use $D=B_\xi/(-1-\xi)$, a unit at two congruent to one modulo four since $H^2,R\equiv1\bmod8$. The divisor $-1-\xi$ is a unit by the minimal polynomial. Thus $D=(H^2(x+\theta))/(\theta-1)$ is square, so $(\theta-1)(x+\theta)$ is square for every $\theta$.

In the first case the existing [quartic certificate, §§4–5](../../quartic/paper.md#4-a-rank-certificate) permits only $x=-1/4$. Its local test starts from the square conditions alone and does not assume any real inequality on $x$. We repeat the checks below. In the second case we need a different elliptic curve.

## 2. The negative twist

Order the four values of $\theta$ as follows.
$$
 \begin{aligned}
 c&=u^2+u^3/2,&a&=u^2-u^3/2,\\
 b&=4-5u-u^2+3u^3/2,&d&=4+5u-u^2-3u^3/2 .
 \end{aligned}
$$
They satisfy $2Y^4-16Y^3+20Y^2-8Y+1=0$. Put $T=2(1-c)$. Since
$$
 T(a-1)(b-1)(d-1)=1,
$$
the three square conditions for $a,b,d$ give a point on
$$
 E_T:\quad Y^2=X(X-r)(X-t),\qquad
 r=T(a-b),\quad t=T(a-d),\quad X=T(x+a).
$$
Indeed the right side is $T^3(x+a)(x+b)(x+d)$, differing from the product of the three squares by $T^4$. For the even-$P$ case take $T=1$ instead.

Both curves have rank at most two over $K$. The [GP certificate](thirty-two.gp) repeats the full two-descent of [the quartic proof, §4](../../quartic/paper.md#4-a-rank-certificate) on these curves. We recall the steps so that the role of the finite calculations is explicit.

1. The square classes of $X,X-r$ inject $E_T(K)/2E_T(K)$ into two copies of the square-class group, using the usual limiting values at two-torsion and infinity. Outside the unique prime over two the three roots are distinct modulo every prime and integral, and a pole has even order. Thus class number one leaves two copies of the space generated by the four unit classes and a generator of the prime over two. This gives ten binary dimensions.
2. At each real place the signs on the bounded interval between the two smallest roots of the cubic, together with the positive signs on the unbounded component, impose one linear equation. Six dimensions remain.
3. At the dyadic place $v$ the local image has dimension $2+[K_v:\mathbb Q_2]=6$, by full rational two-torsion and the formal group index for doubling. The script supplies six independent local images for each twist, testing that the cubic is a local square at each abscissa. It compares valuation parity and unit classes modulo the ninth power of the prime, sufficient by Hensel's lemma.
4. Membership in the local image leaves four dimensions. Subtract two for the rational two-torsion to obtain the upper bound two.

## 3. The local direction test

The [Python check](audit_thirty_two.py) uses the arithmetic routines of [the quartic test](../../quartic/local.py). At the inert prime 5 both curves have good reduction. For the new twist take $M=608$ and the two points
$$
 \begin{aligned}
 G_1&=(T(a-1),T),\\
 G_2&=(5+6u-u^2-2u^3,15+21u-3u^2-7u^3).
 \end{aligned}
$$
The script checks the equations exactly and verifies that $MG_i$ reduce to infinity. Put $Z=-X/Y$ at infinity. In ascending powers of $u$, the vectors $Z(MG_i)/5\bmod5$ are
$$
 (2,0,0,2),\qquad(0,4,2,0).
$$
Write $W$ for their $\mathbb F_5$-span. These are the reductions of the elliptic logarithms divided by five. Independence and the rank bound imply that the leading direction of the logarithm of any nonidentity global point in the kernel of reduction lies in $W$. Indeed express that logarithm in the $\mathbb Q_5$-span of the two displayed logarithms after clearing any torsion. Taking out the minimum valuation of the coefficients leaves a nonzero vector modulo five by independence. This requires no choice of a saturated basis.

A pole of $x$ at five would give a nonzero direction $v\in W$ with $Tv^2$ in the prime field, since $XZ^2$ reduces to one. The script checks that none exists. For integral $x$ enumerate $x_0\bmod5$ and keep all four square conditions, using the separate multipliers $\theta-1$. For each surviving $Y$ modulo five, lift the point with $x=x_0$ to a local point $B$. The ordinates are units. The check verifies that $MB$ reduces to infinity and tests
$$
 \frac{Z(MB)}5+j\frac{MT}{2Y}\in W\bmod5,\qquad
 x\equiv x_0+5j\bmod25 .
$$
This is the first-order expansion of the elliptic logarithm for $dX/(2Y)$, as detailed in [the quartic proof, §5](../../quartic/paper.md#5-local-computation-and-uniqueness). In each surviving disc $MT/(2Y)$ lies outside $W$. Thus two rational coordinates in the same disc with the same residual ordinate must coincide. Otherwise subtract the global points and take the leading digit of the logarithm at the actual valuation of the difference of the coordinates. It would be a nonzero scalar multiple of this excluded direction.

| Twist | Initial discs including both signs | Surviving values of $x\bmod25$ |
|---|---:|---|
| $1$ | 4 | $-1/4\bmod25$ |
| $2(1-c)$ | 6 | $20,24$ |

Since $x=-(Q/H)^2$, residue 20 is impossible. A negative square divisible by five is zero modulo 25. Both remaining signs at 24 are realized by $G_1$ and its negative, with $x=-1$. The uniqueness test leaves only this coordinate. For the first twist both signs are realized at $x=-1/4$ as in the earlier certificate.

Finally $x=-1$ or $-1/4$ gives
$$
 \frac{\alpha}{\beta}+\frac{\beta}{\alpha}=\frac H Q\in\{\pm1,\pm2\}.
$$
Each gives a root of unity, a contradiction.

See also the [independent computation](independent-32.md) using a different unit basis and direct calculations in finite rings.

## Checks and scope

Run from the sieve directory in the repository.

~~~sh
gp -fq thirty-two.gp
python3 -B audit_thirty_two.py
~~~

These are finite certificates within a paper proof. They depend on the indicated earlier arguments and the standard descent and elliptic Chabauty facts cited in [the quartic references](../../quartic/paper.md). There is no Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
