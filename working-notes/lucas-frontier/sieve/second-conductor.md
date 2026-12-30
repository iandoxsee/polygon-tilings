# A second conductor can double the dimension of square products

**Proof draft for review.** In the setting of [the Mersenne obstruction](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure), take a hypothetical unbounded family of cube-full failures for fixed odd coefficients and nonreal roots. Thus $q\equiv-1\pmod{24}$, $3\nmid n$, $d=(q-1)/2$, $m=\operatorname{rad}(n)$ and $t=n/m$. A unique nontrivial simple component $V$ is detected at $q$, of size $b+1$ with $b=2^r-1$. Write $\chi$ for the map from the binary group algebra of $G=\mathbb F_q^\times/\{\pm1\}$ to $V$, $R$ for the sign row of $E_3$, and $f_j$ for the sampled comparison rows in [the original-angle proof](original-angle.md#4-more-than-one-comparison-at-no-extra-cost).

**New necessary condition.** For all sufficiently large such failures, for every odd prime $p\mid n$ other than $q$, and all $j\mid 2t/(pq)$,
$$
 (1+\chi(h_p))\big(\chi(f_{pj})+\chi(h_p)\chi(f_j)\big)=0. \tag{1}
$$
By the [inverse argument](inverse-orbit.md) the first factor never vanishes. In particular $\chi(f_{2p})$ and $\chi(f_{2p^2})$ are prescribed nonzero multiples of $\chi(f_2)$. No bound on the relative sizes of $p,q$ or the number of coefficient primes occurs in this implication.

The point is that a component detected after adding the conductor $p$ gives **two copies** of the old additive space of size $b+1$. Its action still factors through a group of order at most $2b$. This rules out the uniformly balanced orbit responsible for the loss in the previous argument.

![One or two binary layers](inverse-orbit.svg)

## 1. Work above the conductor $pq$

Set $N=pq$, $k=m/N$, $L=\mathbb Q(\zeta_N)^+$ and $G'=(\mathbb Z/N\mathbb Z)^\times/\{\pm1\}$, where the unit group here means $(\mathbb Z/N\mathbb Z)^\times$. By the Chinese remainder theorem we can identify $G'$ with $G\times\mathbb F_p^\times$ by choosing the representative square modulo $q$. The first factor acts by inertia above $q$. Put $z=(b_0/a)^t$ with $a,b_0$ the roots. As in [the comparison](original-angle.md), use
$$
 F_i(X)=\prod_{u=\pm i}\prod_{\operatorname{ord}(\xi)=k}(1-\zeta_N^u\xi X),
 \qquad D_i=a^{2t\varphi(k)}F_i(z).
$$
Every ratio along the first factor has even finite valuations. Indeed outside the index primes disjointness holds as before, and no smaller index prime can occur since the reduced order retains $q$. The first factor fixes each place above $q$, and even acts trivially on local square classes there: the residue characteristic is odd so the uniformizer and residue bits give a two-dimensional space, with inertia fixing the residue-unit line and the valuation quotient. Its image therefore has order at most two, whereas $|G|$ is odd.

Let $f'_j$ be the signs of
$$
 Z=-\frac{(a^j+b_0^j)^2-Q^j(2+\eta_1)}{1+c\eta_1},\qquad
 \eta_i=\zeta_N^i+\zeta_N^{-i},\quad c=\pm1,\quad c\equiv Q^j\pmod4 .
$$
The denominator is a unit by the sine identities, and $Z\equiv1\pmod4$ since $3\nmid j$. The $D_i$ are dyadic units. At odd divisors of the numerator away from $q$ we have $z^2=1$ on reduction. The residue characteristic cannot be $p$ since an element of order $q$ would have to occur in the reduced root ratio, impossible since $q>p+1$. Thus $F_i(\pm1)$ are units there and their ratios are squares by the same sine identities as at prime conductor, with $N$ replacing $q$. Pairing $Z$ with the first-factor ratios therefore gives totally positive products for every subset in $f'_j I_G\mathbb F_2[G']$, with $I_G$ the augmentation ideal of the first factor.

Projecting rows from $G'$ to $G$ means taking real signs of relative norms. Write $R'$ for the sign row of $E_3$ at $N$. Then up to constant rows the projections are
$$
       R'\mapsto (1+h_p)R,\qquad
       f'_j\mapsto f_{pj}+h_p f_j .
$$
Indeed the $p$ lifts of an exponent $i$ mod $q$ give all $p$th roots of $\zeta_q^i$, and the excluded lift has value $\zeta_q^{i/p}$. For the numerator of $Z$ this gives the factor at sample $pj$ divided by the factor at sample $j$ with exponent $i/p$. For the denominator use traces of third or sixth roots, unchanged by powering by $p$, since $p>3$ and $c$ does not change. The same calculation gives the formula for $R'$.

## 2. One more binary layer

If (1) fails, both $f'_j$ and $(R')^*$ survive after projection followed by $\chi$ because $\chi(R^*)\ne0$. Project by the idempotent for $V$ on the first factor and the trivial character of the odd part of $\mathbb F_p^\times$ on the second. The corresponding summand is
$$
                     B=V[X]/(X^u),\quad u=2^{v_2(p-1)},
$$
with $1+X$ the cyclic generator of the 2-part. Both rows are units there by reduction modulo $X$. Thus all subsets in $B$ give positive products with even valuations.

They are all squares. Indeed [polarization §1](polarization.md#1-the-statement) with a difference of sign bits annihilates the ordinary classes modulo two on $B$: the additional factors are powers of a difference $1+g$ with $g$ generating the first factor, invertible on $B$. Projection by the idempotent, as in [the half-ideal argument](one-character.md#2-the-half-ideal-and-the-unit), kills the corresponding part of the two-torsion. The unit space modulo squares on this summand has dimension $u\dim_{\mathbb F_2}V$ over $\mathbb F_2$. Indeed restrict Dirichlet's representation to the odd part of $G'$ before reduction modulo two. It is $u$ copies of the regular representation minus a trivial character. This multiplicity survives reduction since the group has odd order (equivalently lift the idempotent over the 2-adic integers and compare ranks). Torsion contributes only on the trivial component. Thus the inverse-embedding signature map, surjective on $B$ via $(R')^*$, is injective there as well.

Use just $W=X^{u-2}B$. The scalar action on it has image of order at most $2b$, since $(1+X)^2=1+X^2$. For every subset $S\in W$ choose a root of $D_S$ in $L$. The kernel of the action on $W$ acts on each root by signs. Its odd part therefore fixes them all, and so do squares of elements of its cyclic 2-part. Consequently all these roots live in a common subfield of degree at most $4b$, and $F_S(z)$ has a root in its compositum with the root field after dividing by $a^{t\varphi(k)|S|}$.

## 3. The degree cost is now linear in $b$

There are $(b+1)^2$ subsets and at most $4b\omega(Q)$ small places in the common field. The [Gram estimate](odd-return.md#3-a-short-product-with-biased-signs), using the local signs of the chosen roots relative to the individual series, gives two different subsets with absolute weighted correlation $\gg_Q b^{-1/2}$ since $b\to\infty$. Divide the product of their roots by the factors occurring twice. This supplies a nonempty proper symmetric difference $S$ with bias of that size after a sign choice. Properness follows because all subsets lie on a nontrivial first-factor component, excluding the full set.

For the [uniform height estimate](odd-return.md#4-uniform-height-estimate), the linear coefficient of $F_S$ is a dyadic unit somewhere. Indeed the primitive powers of $\zeta_N$ form an integral basis for squarefree $N=pq$: by the Chinese remainder theorem these are products of the two prime-conductor bases, spanning all powers by expansion. A nonempty sum with coefficients one cannot be divisible by two, and the linear coefficient is such a sum times $-\mu(k)$. Hence the same determinant and height argument yields
$$
                    t\ll_{P,Q} b\varphi(m).
$$
This contradicts $t/(d\varphi(m))\to\infty$ and proves (1).

The test imposes relations at all sampled levels, but does not prove that a relation must fail. Ian Doxsee used Astra 6.3 extensively. Draft only, without Lean verification.

## 4. Consequences beyond the norm

The [inverse-component argument](inverse-orbit.md#3-what-every-surviving-cube-full-failure-would-require) excludes trivial action by every smaller index prime.

There is a further restriction even when (1) holds. In §2, $(R')^*$ remains a unit on $B$ since $h_p$ is nontrivial on $V$. If the image of $f'_j$ is nonzero of $X$-adic order at most $u-2$, then its ideal already contains $W=X^{u-2}B$. Every subset in $W$ gives a positive product by §1, and the half-ideal and unit argument in §2 applies to the submodule $W$ itself. Thus §3 still gives a contradiction. In particular each $f'_j$ must project to a multiple of $X^{u-1}$ on $B$, an invariant vector under the full 2-part of the $p$-action. For $p\equiv1\bmod4$ this requires more than vanishing of the relative norm row.

Run **python3 audit_ocnext.py** for exact sign projection and finite two-layer checks. These do not verify the arithmetic implications. The contradiction when the necessary relations all hold is still open.
