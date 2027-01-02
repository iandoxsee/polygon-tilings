# A projected unit test for the last six pairs

[Main calculation](profile41.md) · [Checks](profile41-checks.txt) · [Two local implementations](check-moving41.sh)

**Proof draft.** The older full unit test stops at all six odd conductors in the table. The deficits are 1, 1, 3, 1, 1, 1 respectively. Here we use the unit **digits and signatures together**, keeping only the part moved by the odd subgroup. We give a relative regulator argument for why this can suffice. One comparison between orbits needs a further fixed-class test in §3. This is the only row where the two orbits are outside a single odd subgroup. The arithmetic proof, like the earlier [paired method](paired-core.md), is on paper and needs independent review.

For each row the targets are both $N$ and $2N$. Put $K=\mathbb Q(\zeta_N)^+$, $G=(\mathbb Z/N)^\times/\{\pm1\}$, $d=|G|$, and $J$ the full odd subgroup of $G$. Write $H=\langle g\rangle$ of odd order $h$, and choose the two orbits $H,kH$. The table uses representatives modulo sign.

| $N$ | $d$ | Order of $J$ | $h$ | $g$ | $k$ | Combined rank on the moving part |
|---:|---:|---:|---:|---:|---:|---:|
|1155|240|15|3|164|16|224|
|1365|288|9|3|211|16|256|
|1785|384|3|3|256|2|256|
|1995|432|27|3|106|16|416|
|2145|480|15|5|194|16|448|
|2415|528|33|3|689|16|512|

## 1. Why the combined rank suffices

Use the 2-adic projector $E=1-|J|^{-1}\sum_{j\in J}j$, its binary reduction $e$, and $L=K^J$. In this section $N$ is odd squarefree. Use the real sine units
$$ u_{f,a}=\zeta_f^{(1-a)/2}\frac{1-\zeta_f^a}{1-\zeta_f} $$
for all $1<f\mid N$ and odd $a$ coprime to $f$. Modulo signs take $1\le a<f$. Let $C$ be the group they generate together with $-1$. Conjugates are ratios up to sign. Let $U_K$ denote the units of $K$. The combined map records the real signs and the additive digit
$$ \mathcal L(u)=(\sigma_2 u-u^2)/(2u^2)\bmod 2 . $$
It kills squares. The projected dimension of $U_K/U_K^2$ is $d-d/|J|$ by Dirichlet's theorem and the integral idempotent, since the torsion is fixed. Full rank of the projected columns therefore gives equality of the projected 2-adic unit lattices for $C$ and $U_K$.

Here is the index comparison needed to pass from that equality to ordinary classes. Write $j=|J|$ and denote ordinary class numbers by $h_K,h_L$. We claim
$$
 v_2([E U_K:E C])=v_2(h_K/h_L) ,                             \tag{4}
$$
with the index taken after tensoring with $\mathbb Z_2$ and units written additively. The following proof keeps track of the imprimitive Euler factors.

**Character determinant.** Use log coordinates indexed by $G$, and equip the projected real space with the usual Euclidean volume. Choose convolution coordinates so shifts of a log vector are the regular action. For each character $\chi$ nontrivial on $J$ let $f_\chi$ be its primitive conductor. The transform of $b_f=(\log|1-\zeta_f^i|)_i$ vanishes unless $f_\chi\mid f$. In the latter case it is
$$
 \frac{d}{[\mathbb Q(\zeta_f)^+:\mathbb Q]}\,
 B_\chi\prod_{\ell\mid f/f_\chi}(1-\chi^*(\ell)),
$$
where $B_\chi$ is the primitive log-sine sum over sign representatives. One may invert all character labels, with the corresponding inverse Frobenius convention. The formula follows by lifting residues, multiplying the $\ell$ factors above a fixed residue and removing the one imprimitive factor. By the primitive even log-sine formula $|B_\chi|=\sqrt{f_\chi}|L(1,\overline{\chi^*})|/2$. The analytic class number formula and conductor-discriminant identity therefore give
$$
 \prod_{\chi|_J\ne1}|B_\chi|=h_K R_K/(h_L R_L)
$$
for ordinary regulators. This is the same normalization as in [the degree-21 calculation](arithmetic-903.md). The diagonal operator with eigenvalues $B_\chi$ preserves the real structure.

**The rational lattice before this operator.** In $\mathbb Q[G]$ let $I_\ell$ be inertia, $N_\ell$ its group sum, $P_\ell=N_\ell/|I_\ell|$, and $F_\ell$ a lift of Frobenius modulo inertia. For a divisor $f>1$ set
$$
 A_f=\prod_{\ell\mid N/f} N_\ell\prod_{\ell\mid f}(1-P_\ell F_\ell).
$$
For composite squarefree $N$ the inertia groups of a proper subset of its primes have direct product in $G$ by the Chinese remainder theorem, and generate the relevant reduction kernel. Hence these are precisely the multipliers of $B_\chi$ above. Restrict here to composite conductors, which include all six in the table. The logs of the units are shifts minus the identity applied to $b_f$. These differences generate the full $E$-projected lattice of the $A_f$ after localization at two, since $E$ is an average of such differences over $J$.

We check that $\sum_f E A_f\mathbb Z_2[G]$ has the same covolume at two as $E\mathbb Z_2[G]$. Extend scalars to the unramified splitting ring of $J$ and fix a nontrivial odd-part character $\psi$ of $J$. On this summand the ambient lattice is a group ring on the Sylow 2-group. At a prime where $\psi$ is nontrivial on odd inertia, $N_\ell$ vanishes and $1-P_\ell F_\ell$ is 1. Such a prime must occur in $f$, and at least one exists. At the remaining primes the 2-inertia groups form a direct product, even after quotienting by simultaneous sign, since at least one prime was omitted. Their orders are $b_\ell$. Discard odd unit factors in $N_\ell$, writing $S_\ell$ for the sum of the cyclic group of order $b_\ell$ with generator $t_\ell$. Write $D_\ell=1-(S_\ell/b_\ell)F_\ell$, allowing the odd character scalar in $F_\ell$.

Take representatives of the cosets of that direct product. Multiply each representative by all tensors of choices
$$
 S_\ell,\quad t_\ell^a D_\ell\quad(0\le a<b_\ell-1).
$$
These span the specified lattice. Indeed the translates missing the last exponent can be completed using $S_\ell D_\ell=S_\ell(1-F_\ell)$. The correction has one fewer $D$ and arbitrary translates of it are handled by induction on the number of $D$ factors. The ordinary tensor basis uses $S_\ell,t_\ell^a$ with the same exponents. On replacing $t_\ell^a$ by $t_\ell^aD_\ell$ each correction contains an extra $S_\ell$ factor. Multiplication by any group element preserves the span with a prescribed set of sum factors. Ordering by their number gives a triangular change of determinant one over the fraction field. This proves the covolume assertion, including when Frobenius involves several other primes.

**Unit volume.** The covolume of $E\mathbb Z[G]$ is $j^{-d/(2j)}$ (one projected coordinate block per coset). The covolume of the orthogonal projection of the unit log lattice is
$$
 \frac{\sqrt d\,R_K}{\sqrt{d/j}\,j^{(d/j-1)/2}R_L}.
$$
Indeed the intersection with the invariant space consists of logs of units of $L$. A unit invariant in absolute values transforms by signs, trivial on an odd group. Taking the quotient of volumes now gives (4), since the remaining factor $1/j$ is odd at two. In particular, full combined rank forces $E\mathrm{Cl}(K)[2^\infty]=0$. Norm and extension identify the invariant 2-part with that of $L$ because $j$ is odd. The same vanishing holds on the part moved by any $H\subseteq J$.

Consequently a projected square class with even valuations everywhere finite, trivial signs and zero digit is zero. Its quadratic extension is unramified at finite places, including the places above 2 by the digit criterion, and split at infinity. Apply ordinary class field theory and equivariance, as in [orbit ambiguity §2](orbit-ambiguity.md). Equivalently, here the ideal half is principal on the moving part, and the combined unit map is injective there.

## 2. Starting the two orbits

Use [paired-core §1](paired-core.md) with $s=1,-1$ at $N,2N$, $x=s(P^2/Q-2)$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$ and $B_i=sQ(x-\eta_i)$. For every $\ell\mid N$ we have $N/\ell>\ell+1$ and $N/\ell>6$. Hence no index prime can divide $B_i$ or the correcting units by [the reduction calculation](composite-lift.md). At failure the other valuations are even. The sign of $B_1$ is a prefix up to complement in the ordered real embeddings.

Both programs test the reciprocity equations of [orbit ambiguity](orbit-ambiguity.md) against all the sine units above. If $Q\equiv2\bmod4$, the projected digit $e\eta_1^2$ is incompatible with every projected prefix. Otherwise put $U_i=B_i/\lambda_i$ with $\lambda_i=1$ for even $PQ$, and $\lambda_i=1+c'\eta_i$ with $c'=\pm1$ congruent to $sQ$ modulo four for odd $PQ$. As in [composite orbit §4](composite-orbit.md), the projected digit of $U_1$ is zero. The only projected signs compatible with reciprocity are zero. Thus $e[U_1]=0$ by §1. The classes are constant in each $J$-coset. This suffices for both orbits in every row except the one with $H=J$.

## 3. When there is only one odd orbit available

At $N=1785=3\cdot5\cdot7\cdot17$, $H=J$ has order three. Take $M=K^H$. The class of $U_1$ is the restriction of that of $v=N_{K/M}U_1$ by odd degree. For $k=2$ we need $w=v/(kv)$ square in $M$. Its valuations are even and its digit zero after restriction to $K$, so its quadratic extension is unramified at every finite place already over $M$. Its signs are positive. Indeed constancy on $H$-cosets forces the interval of negative signs of $U_1$ or its complement to be empty or full. [central41.py](central41.py) checks all cuts against the three possible endpoints.

At $l=42841\equiv1\bmod 8N$ the [auxiliary-prime comparison](inertia-reduction.md#supplying-the-auxiliary-splitting) applies. The nonzero characters of $x-\eta_i$ (with the appropriate correction) must agree within each $H$-coset. Two computations enumerate $\mathbb P^1(\mathbb F_l)$ allowing zero entries. The only uncorrected survivors are $2,-2,\infty$, and the corrected survivors only the correcting center. These have no zero entries and have the same characters across all cosets. Thus $w$ splits above $l$.

**Central extension test.** If the space of everywhere unramified square classes in $M$, positive and split above $l$, is nonzero, it contains a nonzero fixed class for the abelian 2-group $T=\mathrm{Gal}(M/\mathbb Q)$ by [the fixed-vector lemma](InertiaReduction.lean). Denote the associated field by $A=M(\sqrt u)$. It is Galois over $\mathbb Q$, with central kernel of order two. Commutators define an alternating binary form on $T/2T$. Its dual coordinates are the characters of $21,5,17$, by the Chinese remainder theorem and the real sign constraint.

An inertia generator at $p\mid N$ commutes with the local Frobenius lift. Indeed the commutator lies in inertia and the central kernel, whose intersection is trivial by unramifiedness over $M$. In the indicated coordinates inertia is $(1,0,0)$ at 3 and 7, $(0,1,0)$ at 5, $(0,0,1)$ at 17. Frobenius is computed on the unaffected coordinates by Legendre symbols. For entries $(b_{12},b_{13},b_{23})$ these constraints give $b_{12}=b_{13}$ and $b_{23}=0$. If all vanish, $A$ is abelian over $\mathbb Q$, totally real, tame at the odd primes of $N$ and unramified elsewhere. Its conductor divides $N$, impossible since $M$ already contains the maximal real abelian 2-extension of this conductor.

For the only nonzero form use
$$
 t=(19+\sqrt{21})/2,\qquad t\bar t=85 .
$$
The field $M(\sqrt t)$ is Galois with exactly this commutator. A lift flipping $\sqrt{21}$ sends $\sqrt t$ to $\pm\sqrt{85}/\sqrt t$, whereas a lift fixing $\sqrt{21}$ and flipping $\sqrt{85}$ acts by a sign on $\sqrt t$. These two actions anticommute on $\sqrt t$ (also proving $\sqrt t\notin M$). Thus the form is the wedge of the characters of 21 and 85. It follows that $M(\sqrt{ut})$ is abelian over $\mathbb Q$ by cancellation of the forms. Its conductor divides $8N$. Indeed $t$ is integral of norm 85, the extensions add at most quadratic ramification over $M$, odd ramification is tame, and inertia at 2 has exponent at most two so the dyadic conductor divides 8. Kronecker–Weber now forces splitting at $l$. But $u$ splits there and $t$ is nonsquare for both choices $\sqrt{21}=\pm10180\bmod l$. This contradiction proves the needed vanishing.

## 4. The global and local halves

We use [the paired division criterion](orbit-ambiguity.md#4-global-halves-from-the-paired-test) and [the all-depth local calculation](closed-orbit.md#4-applying-the-result-to-lucas-failures) as paper inputs. The starting classes above supply the product square over $K^H$ by the two-orbit argument in [paired-core §2](paired-core.md). At each index prime the images of the orbits modulo the complementary conductor are disjoint up to sign, or $H$ is contained in the decomposition group. The [collision lemma](geometry25.md) therefore removes all projected valuation bits. Both programs check this condition, including the order-five case.

For each center the linear map from the two projected sign vectors to their unit reciprocity vectors and adjacent-pair mismatches is injective. Thus zero projected digits imply trivial projected classes by §1, giving global halving. For the obstruction to a half use the two digit reciprocity vectors and zero mismatch modulo the image of that linear map. The first implementation eliminates sign and mismatch columns explicitly. The second parameterizes adjacent pairs first, removing one common parity per embedding, and computes in the tensor trace basis. The rank data, constant across the five centers at each conductor, are as follows.

| $N$ | Full sign columns | After pairing first | Torsion | Including branch masks |
|---:|---:|---:|---:|---:|
|1155|320|160|0|3|
|1365|384|192|32|39|
|1785|512|256|0|15|
|1995|576|288|0|11|
|2145|768|384|0|7|
|2415|704|352|0|3|

The last two columns equal $2(r-b)$ and $2r-b-1$ for the dyadic place counts of $K,K^H$. Both implementations exclude all required deep and shallow cases. At 1365 the terminal trace equations are insoluble, and elsewhere the terminal vector survives reduction by the required torsion or branch span. Even centers need only the deep test. The computations give the hypotheses of the cited local theorem. Subject to these arguments, failure is impossible in each of the twelve rows.

Run **sh check-moving41.sh** and **python3 central41.py** in this directory. See [the log](profile41-checks.txt), [polynomial computation](moving41.py), and [tensor computation](audit-moving41.py). These verify finite calculations with shared mathematical dependencies. The regulator argument, class field theory, geometric division and the transfer from these tests to a contradiction have not been formalized here.
