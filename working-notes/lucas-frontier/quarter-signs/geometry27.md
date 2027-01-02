# Several rational disks, and a limitation of the plane test

[Previous criterion](plane-test.md) · [Formal logarithm used here](orbit-descent.md#4-formal-neighborhoods-and-interpolation)

**Uniform paper criterion.** Let $G$ be monic integral of degree $2g+2$, squarefree modulo two, with odd coefficient of $z^{2g+1}$. Assume $G(-2)=G(0)=G(2)=1$. The old requirement that the saturated rational logarithms of $C:y^2=G(z)$ contain the first two coordinate directions modulo two is **automatic** for every $g\ge2$. In these coordinates differential $j$ is $z^j dz/(2y)$ for $0\le j<g$.

Here is a stronger test. In addition suppose $G(-1)=G(1)=1$ and $g\ge10$. Count distinct rational abscissae giving rational points in the following three dyadic regions.
* $a$ in $2\mathbb Z_2$, excluding 0,
* $b$ in $-1+2\mathbb Z_2$, excluding $-1$,
* $c$ at infinity or with negative valuation, counting infinity once.

Then
$$
 \operatorname{rank} J(\mathbb Q)\ \ge\ \min(a,3)+\min(b,3)+\min(c,2).
$$
In particular the six known abscissae force rank at least four, and **any additional rational abscissa forces rank at least five**. If the hypotheses at $\pm1$ are omitted, the same estimate omitting $b$ holds for $g\ge6$. This is a conditional exclusion via rank, with no uniform upper bound asserted.

## Full finite disks at two

At either finite center $s=0,-1$ write
$$
 G(s+t)=1+F_1t+F_2t^2+\cdots .
$$
Since $G(s+2)=1$, $F_1$ is even and $F_1/2\equiv F_2\bmod2$. For $t=2X$ the branch $Y(0)=1$ of the square root extends analytically to the **whole closed disk** $|X|_2\le1$. Indeed take $\lambda\in\{0,1\}$ congruent to $F_2$ modulo two and solve
$$
 Y=1+2\lambda X+4K,\qquad
 K+2\lambda XK+2K^2=\big(G(s+2X)-(1+2\lambda X)^2\big)/8.
$$
The right hand side is integral, and moving the last two terms to the right gives a strict contraction on integral restricted series. In each degree $i$ the coefficients of $K$ have valuation at least $i/3-1$. This holds for the right side (in degrees $i\ge3$ use $i-3$), and the bound is preserved by iteration. Thus $Y_1$ has valuation at least one and $Y_i$ has valuation at least $1+i/3$ for $i\ge2$. The same bounds hold for the inverse by geometric expansion because a product of $i$ linear coefficients has valuation at least $i$, and a product with a higher coefficient gains at least $1+i/3$. In addition $v_2(Y_5)\ge4$ since the degree-five coefficient on the right is divisible by four, $K_4$ is even, and the degree-five term in $K^2$ is even.

Evaluate logarithms of point differences from $(s,1)$ by integrating $P(s+2X)dX/Y$ for polynomial numerators $P$ of degree below $g$. At any rational abscissa admitting a rational point, either sign is available so the chosen branch gives a rational point. These integrals compute the actual Jacobian logarithms even if the center is singular in reduction. They are restricted series by the coefficient bounds. Multiply the Abel map by a sufficiently large power of two and the integrals by the same power so the latter lie inside the inverse logarithm's convergence disk in Gauss norm. The two analytic maps agree near the origin by the generic differentials, hence throughout by the identity principle. Divide back in the logarithm space.

For the automatic plane use $s=0$ and the abscissae $2,-2$. Here $G(z)-1$ is divisible in $\mathbb Z[z]$ by $z(z^2-4)$, so $4\mid F_1$, $\lambda=0$ and the bound $1+i/3$ holds also in degree one for both series. The difference between their points of ordinate 1 has log congruent to $2e_0$ modulo four by the [four-step expansion](genus-anchor.md#expansion-used-in-both-arguments), since $G'(2)$ is divisible by four. At $X=1$, the coefficient for differential $j=1$ in the log from zero is
$$
 \int_0^1 2X/Y\,dX\equiv1\pmod2,
$$
and all $j\ge2$ give even entries. The zeroth entry is integral. Indeed the term of degree $i\ge1$ of the inverse contributes valuation at least $j+1+\lceil i/3\rceil-v_2(i+j+1)$, nonnegative for $j=0$ and positive for $j\ge1$. The constant term contributes $2^j/(j+1)$. This supplies $e_1$ up to $e_0$ unconditionally.

## Separating logarithms even when abscissae are very close

For each finite disk prescribe up to three different numerators, indexed by $j=0,1,2$. Prescribe the first four Taylor coefficients at the target center by
$$
 P(s+2X)\equiv (j+1)X^jY(X)\pmod{X^4}.
$$
Set the first four at the other center to zero, when used. These prescriptions in $z-s$ have coefficients in $\tfrac14\mathbb Z_2$, since $Y_i$ is divisible by two for $i>0$. At infinity prescribe zero constant and linear terms in $Q(t)=t^{g-1}P(1/t)$. Conversely, for the two infinity rows use $Q(t)\equiv1/2$ or $t/4$ modulo $t^2$ and zero finite jets. Such polynomials exist with all coefficients in $\tfrac14\mathbb Z_2$. To do this, fix the two highest coefficients first, then interpolate degree below eight (below four for just one center) by CRT since the centers differ by a unit.

On a finite disk the primitive from zero for its own row is $X^{j+1}$ modulo two **coefficientwise**, and zero modulo two for any other disk's row. To check the tails, terms of $P(s+2X)$ of degree $i\ge4$ have valuation at least $i-2$. The omitted part of $(j+1)X^j Y$ in that degree has valuation at least $1+(i-2)/3$. After multiplication by $1/Y$ each bound can be replaced by their minimum in degree $i$, by the inverse coefficient estimates. Indeed a term of degree $l\ge4$ in either omitted series has valuation at least $1+(l-2)/3$, and multiplication by the inverse coefficient in degree $i-l$ gains at least $(i-l)/3$ even for the exceptional linear coefficient. Integration costs $v_2(i+1)$ bits. The lower bound strictly exceeds this cost except possibly at $i=7$. There the direct omitted coefficient has valuation at least four by the bounds on $Y_7,2Y_6,Y_5$. Products with an inverse coefficient of degree at least two have valuation at least four by rounding up $2+5/3$. For the inverse coefficient of degree one, both omitted terms of degree six have valuation at least three, giving at least four together.

At infinity write $t=1/z$, $F(t)=t^{2g+2}G(1/t)$ and $yt^{g+1}=1+2X$. Solve $F(t)-1=4(X+X^2)$ for $t$ by an integral inverse power series, since $F'(0)$ is odd. Every rational point reducing to infinity belongs to this parametrization because its normalized ordinate is odd and the solution for $t\in2\mathbb Z_2$ is unique. Use $X=-1$ for the opposite infinity. The differential becomes $-2Q(t)dX/F'(t)$. The two designated primitives are $X,X^2$ modulo two respectively, while all other rows give zero. For the second one, the linear term in $4(X+X^2)$ contributes $-2(X+X^2)dX/F'(0)^2$. Terms of order $m\ge2$ in that argument contribute valuation at least $2m-1-\lfloor\log_2(2m+1)\rfloor\ge1$ after integration. The first row's linear correction has an extra bit as well.

Now select the stated numbers of points in each disk and the same number of its initial rows. The determinant of their logarithms as a restricted series in the separate variables factors by
$$
 \prod_{\text{disks}}\left(\prod_i X_i\prod_{i<j}(X_j-X_i)\right).
$$
Each column vanishes at zero, and columns within a disk agree at equal arguments. Division by these factors preserves integrality and restrictedness, by replacing a variable by its difference from another and shifting the power series. Successive divisions are valid since the remaining linear factors are pairwise nonassociate primes. Modulo two the determinant is exactly the displayed product by the block Vandermonde formula. Hence the quotient reduces to one and is a unit on every integral tuple. The evaluations are nonzero even when arguments agree to very high dyadic precision, provided the abscissae are distinct in each disk. This proves linear independence and the rank bound.

## Application to the Lucas square test

For squarefree $n>30$ with at least two odd prime factors, the real trace polynomial $G_n$ has even degree, distinct roots modulo two, next coefficient $-\mu(n)$, and $G_n(\pm2)=1$. See [the earlier geometry](genus-anchor.md). Also $G_n(0)=1$. To see this reduce to odd $n$ by reflection. At a primitive fourth root $\xi$ evaluate $\xi^{-\varphi(n)/2}\Phi_n(\xi)$ by the Möbius product. The magnitudes of $1-\xi^a$ for $a\mid n$ are equal, and the phase cancellation leaves the product of the signs of $\sin(\pi a/4)$. These signs are a character on odd $a$ modulo eight, whose product over all divisors is one because each prime occurs an even number of times.

The same proof at orders three and six gives $G_n(\pm1)=1$ when $3\nmid n$ because the sine signs on reduced residues are characters modulo six and twelve. If the odd part is $3m$ with $m$ having at least two prime factors, use $G_{3m}(z)=G_m(z^3-3z)/G_m(z)$ at $z=\pm1$. Consequently except for odd part $3q$ with $q$ prime, all five small abscissae occur. The argument above then gives the five-rank requirement for $g\ge10$ whenever $z=P^2/Q-2$ gives a rational point of the untwisted curve. The six known abscissae all violate admissibility. This applies to the positive ordinary square in the [exact test](squarefree-frontier.md). It leaves the twists and the rank upper bound unresolved.

## A rank bound for all twists, independent of the small anchors

Here is a second, local statement requiring no good reduction assumption. Take **any** smooth hyperelliptic curve $y^2=F(x)$ with integral squarefree polynomial of degree $2g+1$ or $2g+2$, $g\ge 2$. Fix a rational nonbranch point $(a,y_0)$ with $a$ integral at two. Write $e=v_2(F(a))$ and choose an integer $m\ge e+3$. Set $L=\lfloor\log_2(g+1)\rfloor$. If $r\le g$ and
$$
 (m-e-2)(g-r+1)\ \ge\ L,
$$
then $r$ further rational abscissae in $a+2^m\mathbb Z_2$, distinct from each other and from $a$, force $\operatorname{rank} J(\mathbb Q)\ge r$. Thus at depth $e+3$ one can take $r$ up to $g+1-L$ and at depth $e+2+L$ up to $g$. In particular, if the rank is $R<g$, the latter disk contains at most $R+1$ distinct rational abscissae. For a nonintegral center one can first pass to the reciprocal chart $x^{2g+2}F(1/x)$.

**Proof.** Write $X=(x-a)/2^m$ and $Y^2=F(a+2^m X)/F(a)$ with $Y(0)=1$. In degree $i\ge1$ the right side has valuation at least $mi-e\ge(m-e)i$. The binomial series for $Y$ and $1/Y$ therefore have coefficients of valuation at least $1+(m-e-2)i$ in each positive degree. Indeed $4^k\binom{-1/2}k$ is even for $k>0$, and the other binomial coefficient differs by a sign and the odd denominator $2k-1$. This proves convergence on the full disk. The differentials
$$
 (j+1)\left[X^jY(X)\right]_{<g}\frac{dX}{Y(X)},\qquad 0\le j<r,
$$
are regular over $\mathbb Q_2$ since the brackets mean truncation to polynomial degrees below $g$. The error of the primitive from $X^{j+1}$ in degree $i+1$, $i\ge g$, has valuation at least
$$
 1+(m-e-2)(i-j)-v_2(i+1)\ge 1.
$$
Indeed $i-j\ge g-r+1+(i-g)$ and $v_2(i+1)\le L+i-g$. The one-disk Vandermonde proof above now applies verbatim.

For any Lucas index $n>30$ write $d=\varphi(n)/2$ and let
$$
 F(x)=A\prod_{i\bmod\pm1}\big(1-(2+\zeta_n^i+\zeta_n^{-i})x\big),
$$
over primitive labels, with any nonzero signed integer correction $A$. This polynomial has distinct roots in characteristic zero, integral coefficients, and genus $g=\lfloor(d-1)/2\rfloor\ge2$ by [the Lean bound](PhiTwelve.lean). The preceding test applies to this whole family. On the untwisted curve $A=1$ the excluded abscissa $x=0$ supplies a center with $e=0$ regardless of $n$. The bound limits additional abscissae $x=Q/P^2$ in a disk given a rank upper bound. It supplies neither the rank bound nor a global absence result. In particular the count of abscissae must not be interpreted as a count over different indices.
