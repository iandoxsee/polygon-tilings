# Automatic local divisibility and sample rank in every genus

[Two-orbit descent](orbit-descent.md) · [Lean group and point-count lemmas](AutomaticSamples.lean)

**Paper theorem.** Let $L$ be a finite unramified extension of $\mathbb Q_2$ with valuation ring $\mathcal O$, residue field $k$ of size $q$, and let
$$
 C:y^2=f(x),\qquad f\in\mathcal O[x]\text{ monic of degree }2g+2,\quad g\ge1.
$$
Assume $\bar f$ squarefree and $J(L)[2]=0$ for the generic Jacobian. Use the proper double-cover model and the formal neighborhoods $\mathcal F_i$ of [the orbit argument](orbit-descent.md#4-formal-neighborhoods-and-interpolation). No assumption on the sum of the roots is needed.

* Every class in $\mathcal F_1$ has a unique half in $J(L)$. The half is an integral Picard class. The class $D=[\infty^--\infty^+]$ has a unique half in $J(L)$ as well.
* Let $k_n/k$ have degree $n$, and $Q=q^n\ge(4g+1)^2$. For each $x\in k_n$ with $\bar f(x)\bar f'(x)\ne0$ form the vector
$$
        V(x)=\frac{\sqrt{\bar f(x)}}{\bar f'(x)}(1,x,\ldots,x^{g-1}).
$$
For **any** fixed allowable $x_0$, the vectors
$$
        \operatorname{Tr}_{k_n/k}(V(x)-V(x_0))
$$
span all of $k^g$ over $\mathbb F_2$. In particular a single predetermined extension suffices. Odd $n$ is convenient for computing half digits of $D$ but unnecessary for spanning.

The first conclusion needs no sample search or size hypothesis. The second ensures that interpolation on the specified domain cannot have deficient rank. It gives no nonvanishing guarantee for the final global sign obstruction.

## 1. Counting integral Picard classes

Write $X$ for the special fiber. Its normalization is $\mathbb P^1_k$, with
$$
               x=z^2,\qquad y=G(z),\qquad G(z)^2=\bar f(z^2).
$$
Indeed $\bar f$ is nonsquare, so $k(X)$ has degree two over $k(x)$, the same as $k(z)$. The parametrization extends across infinity, and the normalization is bijective geometrically and preserves residue fields since squaring is bijective over each finite residue field.

The group $U$ of degree-zero line bundles on $X$ has size $q^g$. Here are details including the singular case at infinity. For the normalization $\nu$, the cokernel of $\mathcal O_X^\times\hookrightarrow\nu_*\mathcal O_{\mathbb P^1}^\times$ is supported at singular points. Global units on both curves are $k^\times$, and degree-zero bundles pull back to the trivial bundle. Thus $U$ is the product of the local unit quotients by the normalization exact sequence. At a singular point these can be calculated modulo the common conductor ideal. Both Artin local rings have the same residue field, so the ratio of their unit counts equals the ratio of their additive sizes. The sum of the $k$-dimensions of the additive quotients is $g$ by the normalization sequence for the structure sheaf and arithmetic genus $g$. This proves the count.

Every class in $U$ is a difference of two effective divisors of equal degree in the smooth open with $x$ finite and $\bar f\bar f'\ne0$, all defined over $k$. To see this, let $Z$ be the reduced complement and twist both a representative line bundle and the trivial bundle by the same sufficiently high pullback of $\mathcal O_{\mathbb P^1}(m)$ under the double cover. Sections of each can prescribe nonzero values at every point of $Z$, by Serre vanishing applied to the ideal of $Z$. This works over the finite ground field. The resulting divisors have the desired support. Every closed point there lifts over the corresponding unramified extension by Hensel's lemma, and summing conjugates gives a lift of its divisor.

Let $\mathcal P$ be the group of degree-zero line bundles on the proper model over $\mathcal O$, viewed in $J(L)$. The model is normal, since it is a hypersurface regular at all codimension-one points. The only vertical prime divisor is the integral special fiber, principal with equation 2. Thus restriction to the generic fiber is injective. Reduction maps $\mathcal P$ onto $U$ by the lifting just proved, with kernel $\mathcal F_1$. One can use the formal Picard functor here, or formal existence for line bundles on the proper model.

The special Picard is killed by two, since on the smooth open doubling a point gives the pullback of its image on the projective line. This argument works after algebraic closure, and the special Picard is smooth by $H^2=0$. Thus doubling maps $\mathcal P$ into $\mathcal F_1$, and in formal parameters $[2]X=2X+2O(X^2)$. Consequently $2\mathcal F_1=\mathcal F_2$ and the induced homomorphism
$$
             U=\mathcal P/\mathcal F_1
              \xrightarrow{[2]} \mathcal F_1/\mathcal F_2=k^g
$$
is injective. Indeed if $2A=2B$ with $B\in\mathcal F_1$, absence of local 2-torsion gives $A=B$. The two groups have equal order, hence this map is surjective. Matching modulo $\mathcal F_2$ and halving the remaining discrepancy proves the first assertion for $\mathcal F_1$. See [double_surjective and formal_half](AutomaticSamples.lean).

For $D$, choose any sufficiently large **odd** unramified degree $n$ so a smooth sample exists, and lift it to $P$ as above. The identity
$$
     2\operatorname{Tr}[P-\infty^+]
       = \operatorname{Tr}[P-\iota P]+nD
$$
has its first term on the right in $\mathcal F_1$. Thus $nD$ is divisible by two, and so is $D$. The argument does not require either infinity section to be Cartier on the model.

## 2. Why geometric Artin–Schreier relations cannot occur

For any closed point of degree $d$ on the allowed open the difference $[P-\iota P]$ of a lift and its involute lies in the formal group over the degree-$d$ extension. Its leading vector is $V(x)$ by evaluation of $x^j\,dy/f'(x)$ in the smooth parameter $y$. Tracing gives $\operatorname{Tr}_{k_d/k} V(x)$. In the difference of two equal-degree effective divisors the contributions of $D$ cancel. By §1 every vector of $k^g$ occurs as the difference of two such sums.

Let a nonzero binary linear functional on $k^g$ be represented, by trace duality, by a nonzero polynomial $A\in k[x]$ of degree at most $g-1$. Its value on the traced vector of a point of degree $d$ is
$$
       \operatorname{Tr}_{k_d/\mathbb F_2} R(z),\qquad
       R(z)=\frac{G(z)A(z^2)}{G'(z)^2},
$$
since $\bar f'(z^2)=G'(z)^2$.

Suppose $R=b^2+b$ over $\bar k(z)$. Then $b$ differs from its coefficientwise $q$-Frobenius by a constant in $\mathbb F_2$. Subtracting the constant Laurent coefficient of $b$ at infinity makes the result Frobenius fixed. Thus $R=b_0^2+b_0+c$ with $b_0\in k(z)$ and $c\in k$. All sample points avoid the poles. The trace on a closed point would be just $d\operatorname{Tr}_{k/\mathbb F_2}(c)$, so the functional would vanish on all equal-degree differences. This contradicts §1. See [no_character](AutomaticSamples.lean). This step rules out geometric splitting, including a constant twist.

## 3. One extension suffices

The smooth projective model of $Y^2+Y=R(z)+c$ is geometrically integral for every $c\in k_n$. Its genus is at most $2g-1$. Indeed $G'$ is nonzero and a square of degree at most $2g$, and $\deg(GA(z^2))\le4g$. Thus the pole divisor of $R$ is bounded by an even divisor of degree $4g$, using the zeros of $G'^2$ and including infinity with allowance $4g-2\deg G'$. In geometric Artin–Schreier reduction each surviving pole has odd order $m$ strictly below its even allowance. Its different exponent is $m+1$ by the standard Artin–Schreier ramification formula. The sum of different exponents is at most $4g$, giving the bound by Riemann–Hurwitz.

If the traced differences over $k_n$ failed to span, choose a nonzero annihilating functional. Its trace bit is constant on the allowed points, so choose $c\in k_n$ of the same absolute trace. Every allowed $z$ now gives two rational points on the twist. At most $3g+3$ geometric base points are excluded, from $G$, $G'$ and infinity. Thus the number $N$ of rational points satisfies
$$
         N\ge 2(Q-3g-2),\qquad |N-Q-1|\le(4g-2)\sqrt Q .
$$
The second inequality is Hasse–Weil. The bounds contradict one another for $\sqrt Q\ge4g+1$, since at $4g+1$ the gap is $6g-2>0$ and it increases thereafter. [trace_bound](AutomaticSamples.lean) checks the squared inequality.

In the five orbit calculations the actual sample field sizes in table order are $2^{27},2^{46},2^{174},2^{22},2^{49}$, exceeding the bound for genera $2,22,28,10,4$. For a product of places vary one component and fix the other components at their references. The theorem concerns the full sample domain. A short random list still needs a rank check if used for explicit interpolation.

## 4. Exact rank and formal halves when there is local 2-torsion

Drop $J(L)[2]=0$ and set $r=\dim_{\mathbb F_2}J(L)[2]$. Let $W$ be the image of $U\to k^g$ in §1. Then
$
 \begin{aligned}
    \dim_{\mathbb F_2} W &=g[k:\mathbb F_2]-r,\\
    Z\in\mathcal F_1:\qquad
    Z\in 2J(L) &\quad\Longleftrightarrow\quad
                      (Z\bmod\mathcal F_2)\in W .
 \end{aligned}
$
For the same size threshold, the sample differences span exactly $W$.

**Integral torsion.** All geometric 2-torsion is defined over a finite unramified extension, since $\bar f$ is squarefree. Over a splitting unramified extension it is generated by branch point differences. These extend to degree-zero line bundles since the branch sections are smooth by $\bar f'\ne0$ at their residues. Moreover if a class in $J(L)$ becomes integral over a finite unramified extension it was already integral. Indeed restrict to a Galois extension, then injectivity of restriction to the generic fiber makes the extending class invariant. Rigidify along the section at infinity, which only requires pullback of an invertible sheaf. The resulting isomorphisms to its conjugates are unique since global units are base units, so they satisfy the cocycle condition and give unramified descent. In particular $\mathcal P[2]=J(L)[2]$.

**Exact dimension.** The kernel of $U\to k^g$ consists of the reductions of $\mathcal P[2]$ by the same matching argument as in §1, now retaining $A-B$ in the kernel of doubling. See [double_kernel](AutomaticSamples.lean). Reduction is injective on this torsion since $\mathcal F_1$ is torsion free. This gives the dimension. Equal-degree sample differences over all closed points span $W$. For a fixed extension, each traced difference belongs to $W$ by lifting both samples and taking the trace of their divisor difference, even for points with smaller residue degree. If the span were smaller, a linear functional vanishing on it but nonzero on $W$ would satisfy exactly the hypotheses used in §§2–3. This proves equality.

**All halves of formal points are integral.** It is enough to produce an integral half after some finite unramified extension. Indeed any given local half then differs from that half by an integral torsion point and descends as above. Over the algebraic residue closure consider the sum of $g$ vectors $V(z_i^2)$ on the smooth sample locus. The column of derivatives for $z_i$ is
$
             \frac{1}{G'(z_i)}(1,z_i^2,\ldots,z_i^{2g-2})^t .
$
Here the denominator of $V$ and all powers of $z_i^2$ are squares. For distinct $z_i$ the determinant is nonzero by Vandermonde. Thus the image contains a nonempty Zariski open subset of affine $g$-space. Every vector is a difference of two points of that open subset since it intersects every translate. All coordinates and sample points involved are defined over some finite residue extension. Lifting the two lists of $g$ samples over the corresponding unramified extension produces an integral class whose double agrees with the desired formal point modulo $\mathcal F_2$. Halve the remaining discrepancy inside the formal group. This proves the integrality assertion and hence necessity of the displayed criterion. Sufficiency is the matching argument over $L$ itself.

**Kummer digits.** A formal point has zero pairwise digits over the unramified splitting field even if its local half does not exist over $L$. Indeed it acquires a half over a further finite unramified extension by the preceding proof. Its pairwise Kummer ratios there are squares. Their dyadic valuation parities and digits are unchanged under unramified extension, with digits embedded in the larger residue field. Thus the parities and digits vanish already over the splitting field. This distinction allows zero digits and a genuine unramified local obstruction to coexist.

## 5. Independent checks on the two disks and second digit

These checks concern [the orbit proof](orbit-descent.md#5-bringing-the-candidate-into-the-formal-neighborhood), with its notation for $F,S_0,T,W,D$. Here $W$ denotes the repeatedly halved point, unrelated to the sample subspace in §4.

The analytic identification on a singular infinity disk can be made inside the generic Jacobian. The formal Picard chart maps its open unit polydisk into the generic fiber by the smooth identity chart. The integral inverse logarithm thus defines an analytic map on every strictly smaller closed polydisk. On the parameter disk scaled by $2^m$, $m\ge3$, the coefficient in positive degree $l$ of the inverse square root has valuation at least
$
                        1+l(m-2).
$
This follows from $4^r\binom{-1/2}{r}=(-1)^r\binom{2r}r$, even for $r>0$. In the shallow singular case $m=2$ with $S_0\equiv0\bmod2$, use instead the bound $1+l$ since the degree-$i$ coefficients of $F(4X)-1$ have valuation at least $i+2$ for every $i\ge1$. The square root itself is $F$ times the inverse square root. Integration after dividing by $2$ costs $v_2(j+l+1)\le\lfloor\log_2(j+l+1)\rfloor$ bits in addition to the factor $1/2$. The scaled primitive therefore converges on the closed disk, taking values in the formal chart with all coordinates divisible by $2^{m-1}$. Its equality with the Abel map near zero extends by the analytic identity principle. This proof never uses the nonsmooth infinity section as a relative Cartier divisor.

For $m\ge3$ and after $m-2$ halvings, all $j=0,l\ge2$ terms vanish modulo eight by
$
                   2+l(m-2)-v_2(l+1)\ge3.
$
The extra bit in the coefficient estimate matters at $l=m=3$. At $j\ge1$ use $1+jm+l(m-2)-v_2(j+l+1)\ge3$. The $l=1,j=0$ term is precisely $-S_0t^2/(8\cdot2^{m-2})$. On the smooth infinity disk when $S_0\equiv1\bmod2$, put $u=v-1$, $b_0=2u+u^2$. Then $\int_0^{-2}b_0\,du=4/3$ and higher powers integrate to multiples of eight by the denominator bound $2i+1-\lfloor\log_2(2i+1)\rfloor\ge3$ for $i\ge2$. The leading vector of the half of $W-D$ is therefore
$
        e'+\left(\frac{1/S_0-q}{2}-[m=3]S_0 q^2\right)e \pmod2,
        \qquad t=2^m q.
$
For rational odd $q$ the coefficient of $e$ modulo a common bit is exactly $(S_0-1)/2\bmod2$. This correction can vary between places, so it must be retained. The [Lean lemmas](AutomaticSamples.lean) verify the three denominator inequalities, conditional on the numerator estimates.

## Verification boundary

The finite group implications and point-count contradiction are formalized. The Picard, normalization, Artin–Schreier, Hasse–Weil and sample-trace inputs are paper arguments.
