# All twist tests from one norm conic per basis class

[Quadratic lift](uniform-projection.md) · [Two-orbit test](split-orbit.md) · [Lean identities](TwistRank.lean) · [Synthetic checks](twist-rank.py) · [Output](twist-rank.txt)

**Paper reduction.** Fix the prime conductor and the odd subgroup $H$ with full projected digit rank. Take a Galois-stable space $V$ of admissible twists. To compute the twist obstruction for **all orbit pairs and centers** with this $H$, one may solve just $\dim V$ norm conics, all with the same right side. The required class and sign bases come from the original field. There is no need to compute units, ideal classes or a regulator in any quadratic extension. The count is of conics only. It does not bound the work of finding $V$, solving one conic or factoring its solution ideals.

## 1. The operator that controls every pair

Use the [quadratic lift notation](uniform-projection.md). Write $K=\mathbb Q(\zeta_p)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $M=K^H$, $e=1+\sum_{j\in H}j$ over $\mathbb F_2$. Let $B=\mathcal O_K/2$, $R=eB$, and $T=e\mathbb F_2^G$ be the projected real signs. Write $L$ for dyadic digits and $N$ for signs. On the projected square classes with even finite valuations the digit map is bijective by the full projected rank assumption, and remains so over the extensions of [the lift lemma](uniform-projection.md#1-lifting-global-division). Write $S:R\to T$ for the signs from the digits. This is an isometry for absolute trace pairing and dot product by Hilbert reciprocity, since the odd pairings of classes of even valuations vanish. Both forms restricted to the projected parts are nondegenerate by self-adjointness of $e$. In particular $S$ is onto.

Let $V$ consist of square classes of $M$ defining totally real quadratic extensions unramified at all finite primes and split above two, or any $G$-stable subspace containing the possible comparisons. Denote the group of $K'=K(\sqrt V)$ over $K$ by $A=V^\vee$. Choose origins on the sheets above each dyadic and real place of $M$, extended compatibly to $K$ so that $H$ fixes the sheet labels. Equivalently, choose local square roots of representatives of a basis of $V$ once per place of $M$.

For $u\in V$ and $d\in R$, prescribe the digit tuple $(g(u)d)_{g\in A}$ upstairs. The signs are
$$
                     T_u(d)+g(u) S(d).                                      \tag{1}
$$
Indeed a sheet translation adds the constant digit tuple $s(u)d$, whose signs are the corresponding pullback. Taking sheet zero defines $T_u:R\to T$, linear in each of $u,d$. For $u\ne0$ this uses only $E=K(\sqrt u)$, with sheets zero and one. Reciprocity there applied to two such columns gives
$$
         T_u(d)\cdot S(d')=T_u(d')\cdot S(d).
$$
The two $T$-by-$T$ terms cancel and the $S$-by-$S$ term is the downstairs pairing.

For any two-orbit curve let $D,y,W,P$ be the local digit map, global odd subset, mask space and mismatch map of the [previous note](uniform-projection.md#3-only-a-linear-number-of-extra-columns). The twist column at $u$ is precisely
$$
      P(T_u^{\oplus2}Dy)\quad\bmod\quad P(S^{\oplus2}D(W)).               \tag{2}
$$
The sheet-dependent term disappears since the global $y$ has zero mismatch. All these tests use the same operators $T_u$.

## 2. Recovering a column by reciprocity

Fix a projected class $a$ with digit $d$. For a nonzero $u$ solve in $K$
$$
                             x^2-u y^2=a.                                 \tag{3}
$$
Here $u,a$ stand for chosen representatives. Such a solution exists by the Hasse norm theorem for cyclic extensions. At a nonsplit place the extension is unramified and $a$ has even valuation. All real and dyadic places split. Write $z=x+y\sqrt u$.

For every projected probe class $b$ with even finite valuations the following recipe gives a sign pairing. Use additive binary Hilbert symbols. At a real or dyadic place $v$ put $z_v=x+y\sqrt u$ in $K_v$ using the chosen origin. At an odd split place choose either root. At an odd inert place put $z_v=\pi_v^{v(a)/2}$ for a local uniformizer. Then
$$
                  T_u(d)\cdot N(b)=\sum_v (z_v,b)_v .                     \tag{4}
$$
At odd places only the parity of the first valuation matters, and at split ones either sheet gives the same parity by (3). Thus the sum is finite. Odd places outside the supports of $a,u$ and the denominators of $x,y$ contribute zero. For example an integral solution with unit norm has two unit factors at such a split place.

**Proof.** Let $X$ be the unique projected class over $E$ with digits $(0,d)$. Its norm represents $a$ by digit injectivity downstairs. Hence $X+e[z]$ has zero norm in square classes, so it is fixed by the involution. By the projected fixed-class argument in [the lifting lemma](uniform-projection.md#1-lifting-global-division), it is the restriction of a projected class $c$ over $K$. Here $c$ can have odd valuations. That argument for fixed classes uses Hilbert 90 before imposing any valuation conditions.

At real places the Hilbert symbols of $X$ against $b$ on sheet zero give exactly the left side of (4). At dyadic places on that sheet they vanish by the zero digit, even valuations and the unramified dyadic Hilbert formula. At odd places $X$ has even valuation. In the inert case the valuation upstairs of $z$ is $v(a)/2$ by the norm formula. Thus at every place the symbol for $X$ on the chosen sheet, interpreted as zero at odd places, is the sum of the symbols for $c$ and for the $e$-projection of the local tuple $(z_v)_v$. At odd places this assertion concerns just valuation parity, preserved on restriction by unramifiedness. Summing kills $c$ by reciprocity. Moving $e$ to $b$ by changing variables in the sum removes it since $eb=b$. This proves (4). The chosen sheet labels at two and infinity must be $H$-compatible in this step.

The projected circular basis gives probes whose signatures span $T$. Thus a single solution of (3) gives **all** coordinates of $T_u(d)$ by binary linear algebra. The right side of (4) is independent of the chosen norm solution. At two it requires the full local symbol, since $z_v$ can have odd valuation. Dropping the uniformizer bit without checking it would be invalid.

## 3. One common right side

Take $d_0=e\bar\eta_1$, where $\eta_i=\zeta_p^i+\zeta_p^{-i}$. Its $G$-translates span $R$ by the real trace basis. Realize $d_0$ using the given projected digit columns and use this single representative $a$ for every conic. Apply (4) for $u$ in a basis of $V$, then use linearity in $u$ to know $T_u(d_0)$ for all $u$.

To transport this to all translates, choose a lift of $\sigma\in G$ to $K'$ by a compatible lift on $M(\sqrt V)$. This is possible by stability and disjointness. It commutes with $H$ since $G$ is abelian and $H$ acts trivially on the latter field. For $w=\sigma u$, write $c_2,c_\infty$ for the masks at the target dyadic and real places respectively, indicating whether the lift sends the old origin to the other sheet in the quadratic quotient for $w$. They are constant along $H$-orbits. They can be determined just by comparing transported local square roots, expressing $\sigma u$ in the basis modulo a square in $M$. For $u=0$ take zero masks. We have
$$
     T_w(\sigma d)=\sigma T_u(d)+c_\infty S(\sigma d)+S(c_2\,\sigma d).   \tag{5}
$$
Indeed the transported digit differs from the desired one by the constant tuple $c_2\,\sigma d$. Formula (1) supplies the real change of origin. The two terms also show independence of the lift, since changing it flips both masks everywhere or neither. This proves the conic count. Merely translating the orbit labels and imposing the original test on a translated twist without moving the test would give unjustified extra equations.

## 4. A rank criterion with no quadratic fields in the observation space

For each admitted pair $H,kH$ use (2) with its own $P_k,D_k,y_k,W_k$. Suppose the possible unknown class $v=[N_{K/M} U_1]$ lies in a binary space $X_0$ with $(1+k)X_0\subset V$ for all selected $k$. Denote (2) by $B_k(u)$. Under the hypotheses of [the deep lift](uniform-projection.md), every failure forces
$$
                    v\in\ker\bigoplus_k B_k(1+k).
$$
For one target pair $k_0$, it suffices that adding the rows of $1+k_0$ to this stacked matrix does not raise its rank on $X_0$. This forces a square comparison on that pair, even when every individual column map has a kernel. Global division, synchronization and a terminal obstruction are still needed on the indicated curve, and the shallow inputs require separate treatment. No general injectivity or new index claim is made here.

The [standalone Lean file](TwistRank.lean) checks the sheet cancellation, symmetry, change of origins and stacked-kernel implications in abstract form. The [script](twist-rank.py) tests transport on finite binary spaces including mismatched sheet choices. These checks do not formalize class field theory or verify actual norm conics.
