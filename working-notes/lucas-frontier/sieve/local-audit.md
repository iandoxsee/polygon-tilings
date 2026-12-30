# Local checks for the orbit descent

**Proof draft for independent review.** These arguments explain two delicate steps in using a monic odd model $y^2=f(x)$ of degree $2g+1$. Work over an unramified dyadic completion $K$ with ring $R$ and residue field $k$, assuming the roots $e_i$ belong to $R$ and are distinct modulo two. The projective model uses $s=1/x$, $v=y/x^{g+1}$ at infinity. Its special fiber is integral since $f$ has odd degree. Its dualizing forms are $x^j dx/(2y)$, $0\le j<g$, with the quotient understood via the hypersurface dualizing sheaf. Write $J_n$ for the formal Picard subgroup of classes trivial modulo $2^n$.

## Approaching a center with possibly singular reduction

Take distinct points $P=(x,y)$, $C=(x_0,y_0)$ with integral coordinates and $x\ne x_0$. Suppose $a=(x-x_0)/(y+y_0)$ has valuation $n\ge1$. Then $[P-C]\in J_n$ and the leading tangent vector, up to a global sign killing itself in characteristic two, is

$$ (a/2^n)(1,x_0,\ldots,x_0^{g-1})\pmod2. $$

Here the reduction of $C$ need not be smooth. On the affine part of the formal curve use the ratio

$$ h=\frac{X-x_0-a(Y+y_0)}{X-x_0}. $$

Its horizontal divisor there is $P-C$. Indeed the numerator cuts out $P$ and $-C$, with all further intersections specializing to infinity. Substitution of $X=x_0+a(Y+y_0)$ gives a polynomial reducing to $Y^2-\bar y_0^2$ of degree two. Dividing by the two monic linear factors for $P,-C$ leaves a unit on the integral affine chart. The denominator similarly cuts out $C,-C$. This argument uses the combined Cartier divisor, so it does not require an individual section through a singularity to be Cartier. On the overlap with a neighborhood of infinity the ratio is a unit congruent to one modulo $2^n$. Its first-order class is the cocycle $-(a/2^n)(Y+y_0)/(X-x_0)$ modulo two.

Pair this cocycle by residues with the stated forms. The integral residue may be evaluated in characteristic zero before reduction. The term containing $y_0$ has zero residue by the hyperelliptic involution at infinity. For the other term the pullback of $X^j dX/(2(X-x_0))$ has residue $-x_0^j$, since $X$ has a pole of order two. This proves the formula. In particular, if a local sign change is required one can work with $P+C$ locally and account for $-2C$ by adding the Kummer column of $C$ to the column of a half. This avoids inverting $f'(x_0)$ at a singular center.

## Completeness of the tangent sample

Use $g$ smooth residue points with distinct abscissas and unit $f'$ away from the branch locus. Their differences from lifts give formal parameters by the Vandermonde determinant on the dualizing forms. In these parameters the image of $[2]$ on $J_1$ is precisely $J_2$. The involution induces inversion and is the identity on the special fiber. Thus the quadratic term of the formal doubling law vanishes modulo two. For instance, the quadratic terms in the inverse and doubling series agree up to sign. Substitution of parameters $2^n w$ now gives $2^{n+1} w$ modulo $2^{n+2}$ for $n\ge1$. Successive approximation proves the image claim and preserves leading vectors.

For a local movement $y\mapsto y+2\delta$ at a smooth point, the corresponding change in $x$ is $4(y\delta+\delta^2)/f'(x)$ modulo eight. Thus primary Kummer digits of $J_1$ vanish. A necessary condition to be a local double is that every secondary character vanish, since $1+4u$ square implies $\operatorname{Tr}_{k/\mathbb F_2}(u)=0$. Put $f_i=f/(X-e_i)$. The character at $e_i$ on this tangent is

$$ \operatorname{Tr}\frac{y\delta+\delta^2}{f'(x)(x-e_i)}
= \operatorname{Tr}\left(\frac{\delta}{f'(x)}\sqrt{f_i'(x)}\right). $$

This follows from $y^2=f(x)$ and trace invariance under squaring. The square root of the derivative is a polynomial of degree at most $g-1$. The character is therefore a linear form on the full tangent vector $(\delta/f'(x))(1,x,\ldots,x^{g-1})$.

These $2g+1$ binary forms have exactly one relation. For any subset $A$ of indices put $F_A=\prod_{i\in A}(X-e_i)$. Then

$$ \sum_{i\in A}f_i'=\big(F_{A^c}F_A'\big)'=F_{A^c}'F_A' $$

in characteristic two. For a proper nonempty subset both derivatives are nonzero by squarefreeness. Nondegeneracy of the field trace pairing gives rank $2g$. Over all $h$ dyadic places, with $d$ the sum of their degrees, the tangent space of local doubles consequently has dimension at most $gd-2gh$. Exhibiting that many independent tangent vectors from actual doubles is enough. The accompanying computation uses the difference of a lifted smooth point and its involution as the double. Once the tangent matches, $J_2=2J_1$ and the zero primary digits on $J_1$ leave only local two-torsion to account for.

These are local arguments. They assume the usual identification of the formal Picard group with a subgroup of the generic Jacobian and the Kummer evaluation law. They do not establish global square-class or class-number assertions.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, computation and writing.
