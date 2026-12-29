# From signatures to missing class-group components

**Proof draft for independent review.** Let $P,Q$ be fixed nonzero coprime integers, $\Delta=P^2-4Q<0$, and suppose the roots of $X^2-PX+Q$ have nontorsion ratio. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $\Delta$ first dividing the sequence at the specified index with odd valuation.

**Claim.** Suppose at least two odd primes divide $n$. Write $m=\operatorname{rad}(n)$, $t=n/m$, $q$ the largest prime of $n$. If $PQ$ is even or $3\mid t$, there is a witness for sufficiently large $q$ whenever
$$
 t\ge C(P,Q)\sqrt q\log q\,\varphi(m).
$$
In particular this applies to cube-full indices with sufficiently large largest prime under these hypotheses, since $t\ge m^2$. No condition on a class group or a multiplicative order is assumed.

**Consequence for both root types.** Combining this draft with the earlier proofs gives a witness at every sufficiently large cube-full $n$ for each fixed nondegenerate coprime Lucas sequence if at least one of the following holds.

* The roots are real.
* $PQ$ is even.
* $9\mid n$.

Here cube-full means that every prime dividing $n$ has exponent at least three. For real roots use [the large-repetition estimate](balanced-pade.md). For complex roots with at most one odd prime use [the prime-power bound](linear.md) and [its extension with powers of two](mixed-binary.md). The claim above covers arbitrarily large largest primes, since $t/\varphi(m)\ge m\ge q$. Bounded largest primes use [the finite-set theorem](fixed-primes.md). In particular, these hypotheses give one threshold for the stated indices for each sequence. The remaining complex case in this deduction has $P,Q$ both odd and $3\nmid n$.

**Idea.** At a failure many ratios of conjugate factors give quadratic extensions unramified at finite places. A circular unit whose signs vary eliminates an entire group of such extensions. We give a direct auxiliary-prime proof in the spirit of Thaine's method. We need only a modest number of independent signs, which we can see where the sine functions first change sign.

![A set of independent signatures found at the first change of sign.](missing-characters.svg)

## 1. A class-group lemma

Let $q$ be a prime congruent to $3\bmod4$, $d=(q-1)/2$, $L=\mathbb Q(\zeta_q)^+$ and $G=\operatorname{Gal}(L/\mathbb Q)$. For odd positive $a$ prime to $q$ use the real unit
$$
 E_a(Z)=Z^{(1-a)/2}\frac{1-Z^a}{1-Z},\qquad u_a=E_a(\zeta_q).
$$
It is a unit by the geometric sum and its inverse using an inverse exponent modulo $q$. The group algebra $\mathbb F_2[G]$ is a product of fields since $G$ is cyclic of odd order. Let $e$ denote the identity idempotent of a nontrivial field component, acting on binary modules by projection.

**Lemma.** If $e$ acts nontrivially on the signs of some $u_a$, then
$$
 e\big(\operatorname{Cl}^+(L)/2\operatorname{Cl}^+(L)\big)=0.
$$

First treat the ordinary class group modulo squares $C$. Suppose $eC\ne0$. Write $e=\sum_\sigma e_\sigma\sigma$ and put $u=\prod_\sigma \sigma(u_a)^{e_\sigma}$ with exponents zero or one. The signs of $u$ are mixed, since they are nonzero in a nontrivial component and a constant sign vector is invariant.

We may choose a degree-one prime $\mathfrak p$ of $L$ over a rational prime $\ell\nmid 2qa$ with
$$
 \ell\equiv1\pmod{4q},\qquad e[\mathfrak p]\ne0\ \text{in }C,
 \qquad u\text{ a nonsquare modulo }\mathfrak p. \tag{1}
$$
Here is the precise Chebotarev argument. Let $H/L$ be the ordinary elementary abelian 2-class field, so $\operatorname{Gal}(H/L)=C$ and $H$ is totally real. Put $F=\mathbb Q(\zeta_q,i)=L(\sqrt{-q},i)$ by the quadratic subfield formula. The three quadratic subfields over $L$ come from $-q,-1,q$, each of constant sign. Thus $\sqrt u\notin F$. Also $H\cap F=L$, since the only real quadratic subextension $L(\sqrt q)$ is ramified at $q$ by the odd valuation $d$ of $q$ there.

In $HF(\sqrt u)/L$ the subgroup fixing $F$ therefore maps onto $C$ and onto $\operatorname{Gal}(F(\sqrt u)/F)$. Choose an element outside both the kernel of the projection to $eC$ and the kernel of the second map. Two proper subgroups cannot cover a group. Chebotarev over $L$ gives (1), as the compositum is abelian over $L$ and primes of residue degree greater than one have density zero. Indeed the chosen primes split in $F$ and their rational primes then split completely in $F/\mathbb Q$.

## 2. The auxiliary unit

Let $M=L(\sqrt\ell)$ and let $\tau$ denote its nonidentity automorphism over $L$. Put
$$
 \delta=\prod_{b\in(\mathbb F_\ell^\times)^2} E_a(\zeta_q\zeta_\ell^b).
$$
This is a unit in $M$. Indeed all factors are cyclotomic units at conductor $q\ell$. Multiplication of $b$ by any square preserves the product. Inverting $\zeta_q$ also preserves it since $E_a(Z^{-1})=E_a(Z)$ and $-1$ is a square modulo $\ell$. The corresponding fixed field is $M$ by the quadratic subfield formula. We have
$$
 N_{M/L}\delta=\prod_{b\in\mathbb F_\ell^\times}E_a(\zeta_q\zeta_\ell^b)
 =\frac{E_a(\zeta_q^\ell)}{E_a(\zeta_q)}=1.
$$
The middle equality follows by multiplying numerator, denominator and monomial separately, using $\ell\nmid a$ and including then removing $b=0$.

By Hilbert 90 write $\delta=\beta/\tau\beta$ with $\beta\in M^\times$. The fractional ideal of $\beta$ is invariant under $\tau$. At each prime $\sigma\mathfrak p$ above $\ell$, define $\lambda_{\sigma\mathfrak p}(u_a)$ to be zero or one according as $u_a$ is a square or nonsquare there. At the unique prime $\mathfrak P$ of $M$ above it,
$$
 \delta\equiv u_a^{(\ell-1)/2}
 \equiv(-1)^{\lambda_{\sigma\mathfrak p}(u_a)}
 \equiv(-1)^{v_{\mathfrak P}(\beta)}\pmod{\mathfrak P}.
$$
The first congruence comes from reducing $\zeta_\ell$ to 1 in the full field. For the last, $\sqrt\ell$ is a uniformizer on which $\tau$ acts by negation, and $\tau$ fixes the residue field.

These are the only ramified finite primes in $M/L$, since $\ell\equiv1\bmod4$. Elsewhere the norm of the invariant ideal has even valuation, by pairing split primes and by residue degree two at inert primes. The norm is principal, so in $C$ we obtain
$$
 b[\mathfrak p]=0,\qquad b=\sum_{\sigma\in G}\lambda_{\sigma\mathfrak p}(u_a)\sigma.
$$
But the identity coefficient of $eb$ is $\sum_\sigma e_\sigma\lambda_{\sigma^{-1}\mathfrak p}(u_a)=\lambda_{\mathfrak p}(u)=1$. Thus $eb$ is invertible in the field component with identity $e$, contradicting (1).

Finally, the kernel from narrow to ordinary class group is the space of real signs modulo signatures of units. The sign space is the regular binary module, so its $e$-component is simple and already filled by the signatures of the conjugates of $u_a$. The kernel contributes nothing on this component, including after reduction modulo squares by right exactness. This proves the lemma.

## 3. Many independent signatures

For the embedding indexed by $1\le j\le d$ the unit $u_a$ is $\sin(\pi aj/q)/\sin(\pi j/q)$. For odd $3\le a\le\sqrt q$, its first negative entry occurs at $j=\lceil q/a\rceil$. These positions are distinct because $q/a-q/(a+2)>1$ when $a+2\le\sqrt q$. All rows have first entry positive. Their sign bits are thus independent even modulo the constant row, by looking at the first nonzero position in any sum.

Consequently the total binary dimension of the nontrivial field components visible in these signatures is $\gg\sqrt q$. By the lemma, each is absent from the narrow class group modulo squares. The dual of that group therefore misses their dual components, of the same total dimension. Passing to the dual may exchange two different components. The dimension bound is unaffected.

## 4. A tensor estimate finishes the proof

Assume failure. The [quartic argument](quartic-return.md) forces $q\equiv-1\bmod24$ for large $q$ in our range. Thus $d$ is odd. Use the pieces $F_i,D_i$, $i\in G$, from [the sign test](odd-return.md#2-how-many-square-classes) with the full degree $d$. Write $z=(\beta_0/\alpha_0)^t$ for the ratio of the characteristic roots raised to $t$. In this normalization
$$
 D_i=\alpha_0^{t\varphi(m)/d} F_i(z).
$$
Since $PQ$ is even or $3\mid t$, the cited valuation and dyadic calculation shows that each $D_i/D_j$ gives a split or quadratic extension of $L$ unramified at all finite places.

The even subsets of $G$, added by symmetric difference, form the augmentation subspace $I$ of the regular module. This space contains each nontrivial simple binary component once. The map
$$
 S\longmapsto \left[\prod_{i\in S}D_i\right]\in L^\times/L^{\times2}
$$
is $G$-equivariant. Each such product is a product of ratios modulo squares, so its class corresponds equivariantly to a quadratic character of the narrow class group by Kummer theory and class field theory. The missing components in §3 must therefore lie in the kernel $\mathcal W$. We obtain $N=|\mathcal W|\ge\exp(c\sqrt q)$ for an absolute $c>0$.

Here is the height argument with this smaller number of vectors. In $K=L\mathbb Q(\alpha_0)$, write $F_S=\prod_{i\in S}F_i$. For $S\in\mathcal W$, $F_S(z)$ is square by even cardinality. Choose $Y_S^2=F_S(z)$. At each small place for $z$ compare $Y_S$ to the convergent square root $f_S(z)$ with constant term one. This gives a vector of signs. Multiply each sign by the square root of its place weight normalized so the weights sum to one, as in [the construction of sign vectors](odd-return.md#3-a-short-product-with-biased-signs). We have $N$ real unit vectors in dimension $M\le d\omega(Q)$, where $\omega(Q)$ counts distinct prime divisors.

Take the $j$th tensor powers with $j=\lfloor c'\sqrt q/\log q\rfloor$ for a sufficiently small fixed $c'>0$. They are unit vectors in a symmetric tensor space of dimension
$$
 R=\binom{M+j-1}j\le \left(\frac{e(M+j)}j\right)^j\le N/2
$$
for large $q$, since $\log R=O_Q(j\log q)$. The Gram matrix has trace $N$ and rank at most $R$. The sum of squares of its entries is at least $N^2/R$, so after removing the diagonal some two vectors have squared inner product at least $1/(2R)$. Before taking tensor powers their squared inner product is therefore at least
$$
 (2R)^{-1/j}\gg_Q j/q\gg_Q 1/(\sqrt q\log q).
$$

For the two different subsets $S,S'$ let $T=S\triangle S'$. The element $Y_S Y_{S'}/F_{S\cap S'}(z)$ is a square root of $F_T(z)$ with local signs the products of the two signs. Hence, after a global sign change if necessary, its matching weight is $1/2+\eta$ with $\eta^2\gg_Q1/(\sqrt q\log q)$. The set $T$ is nonempty and proper since it is even and $d$ odd. By [the uniform height estimate](odd-return.md#4-uniform-height-estimate), valid for shrinking $\eta$,
$$
 t(\log_2 Q)/2\ll\deg(F_T)/\eta^2
 \ll_Q\varphi(m)\sqrt q\log q.
$$
This contradicts the proposed threshold for large enough $C(P,Q)$.

**Scope.** The missing-component argument itself is independent of $P,Q$. The conversion of ratios to class-group characters uses the dyadic assumption stated above. In particular this proof does not settle arbitrary odd coefficients when $3\nmid t$, nor does it reach all squareful indices. See [Granville, §7](https://arxiv.org/abs/1212.6306) for the broader problem.

**Checks and attribution.** Run `python3 -B audit_missing_characters.py`. It checks the signature pivots, the auxiliary norm identity modulo sample primes and the indexing of the class-group convolution. It does not certify the class field theory or the height proof. The auxiliary-prime argument is modeled on the method of F. Thaine, *On the ideal class groups of real abelian number fields*, Annals of Mathematics 128 (1988), 1–18. We give the mod-two proof here and do not invoke a theorem from that paper. No priority or Lean verification is claimed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and checks.
