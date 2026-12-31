# All repeated prime factors can be tested together

**Proof draft.** The [general sign estimate](all-strides.md) allows a choice of local subgroups. Its cost grows rapidly with the number selected. For the subgroups measuring **every drop of a repeated prime**, we remove that cost from the exponent. No prime-count condition remains.

Use the notation $N,G,J,d,E$ of [the comparison](common-failure.md#2-the-trace-selects-all-repeated-primes-at-once), so $N$ is odd and $d=\prod_{p^2\mid N}p\le\sqrt N$. Take $F$ as in [all strides](all-strides.md#1-what-survives-the-projection), a nonconstant folded prefix on units, possibly added to a prefix with fixed endpoint $y=1/3$ or $1/6$. The other endpoint $x$ is arbitrary and may move. Let $W$ be the binary span of the translates of $(1+h)EF$ for $h\in J$. Then
$$
                         \dim W\ \ge\ N^{1/2-o(1)} .                 \tag{1}
$$
At a Lucas failure in the [arithmetic application](stride-window.md), the unprojected differences are orthogonal to all unit signs. Thus (1) bounds the missing signs in the part which cannot be inherited from any level $N/p$ for $p^2\mid N$. Indeed the complementary projection $1+E$ has image the sum of the spaces invariant under the individual order-$p$ kernels. Inversion fixes $E$, so the projections are orthogonal.

![A short additive difference along each repeated prime](every-repeat.svg)

## 1. Two ways to remove a lower level

On the grid $j+kN/d$ each $S_p$ sums translates by the order-$p$ subgroup, as in [the grid proof](common-failure.md#3-a-grid-cannot-hide-four-changes).

* Multiplicatively replace $1+S_p$ by $1+h_p$ with $h_p$ any generator of that subgroup. Each is a multiple of the other in the group algebra. Indeed $(1+h_p)S_p=0$ and $1+S_p$ is a sum of terms $1+h_p^j$. This replacement preserves the translated span.
* On the column grid of units take an **additive** difference with step $k_pN/p$, $k_p\not\equiv0\bmod p$. It kills every function constant on that subgroup's orbits. Thus the product of these differences applied to $EF$ equals the same product applied to $F$. It also works on every multiplicative translate, since $E$ commutes with those translations. No commutation between multiplication and additive shifts is needed.

The first method keeps short supports short. The second lets a small column shift remain small in every translated interval.

## 2. Narrow intervals

Take $a$ the nearer of $0,1/2$ for the single cutoff, and $a=y$ otherwise. If $N|x-a|\le\sqrt N/1000$, then up to a constant the folded support has $O(\sqrt N)$ entries. The proof of [inertia invariance](common-failure.md#4-inertia-squares-suffice) shows $W$ cannot vanish, since even invariance under $J^2$ forces a folded interval constant. Use the multiplicative replacement. A nonzero difference has at most $O(2^{\omega(N)}\sqrt N)$ entries. Its translates cover $G$, and a basis must cover $G$ as well. Since $2^{\omega(N)}=N^{o(1)}$ and $\varphi(N)=N^{1-o(1)}$, this proves (1).

## 3. A random choice of additive differences

Now assume the complementary inequality. Start with the full row space of translates of $EF$. When $J=G$ taking differences costs at most one dimension. When $J$ is inertia at a repeated $q$, the full span already equals $W$ by the first replacement at $q$. For inertia at a singleton $q$ put $m=N/q\le q+1$. If $m<N^{2/5}$ taking differences costs at most $[G:J]\le m$ dimensions, by taking one representative per coset. If $m\ge N^{2/5}$ we instead force a difference inside $J$ below.

Take $B=\lfloor\sqrt N/10^6\rfloor$, unit rows $B<i\le2B$, and columns $X\bmod N$. Start with $(EF)(iX)$ and take additive differences in $X$ at all steps
$$
      6,\qquad 6m\ \text{(only when forcing inertia)},\qquad
      k_pN/p\quad(p^2\mid N).
$$
Retain only columns where every corner is a unit. The last steps preserve unit status. The new rank is at most the full translated rank, or at most $\dim W$ when forcing inertia since columns pair across $6m$ with ratio in $J$. One can work on all unit residues before folding. The original rows and columns are even, so duplicating the entries does not increase rank.

By §1 compute the entries directly with $F$ in place of $EF$. The first shift crosses a boundary on at most $O(B)$ positions per copy. Each row therefore has weight $O(2^{\omega(N)} B)$. Choose the $k_p$ independently and uniformly among nonzero residues. For fixed $i$, the subset sums of the last shifts times $i$ include zero once. A nonzero offset $jN/d$ of additive order $r$ occurs with probability exactly $1/\varphi(r)$, by independent Chinese remainder coordinates. These sums are all distinct.

## 4. A fixed chance to see a change

Put $a_0=x$ for one cutoff and $a_0=y$ for two. Look at $Y=iX$ in a strip of length comparable to $B$ near $Na_0-3i$. Record those $j\bmod d$ for which the pair at $Y+jN/d$ and $Y+jN/d+6i$ has opposite signs. We can make this set contain zero with a bounded chance of avoiding all its other elements.

Use [the crossing argument](all-strides.md#5-why-the-opposite-endpoints-cannot-hide-every-crossing) with $g=d$, $\delta=6i/N$, $R=6$. It only needs $d\delta<1/100$ for the grid separations, which holds since $d\le\sqrt N$. If there is one cutoff or $3\nmid d$, there is at most one other crossing. For two cutoffs and $3\mid d$, retain an interval of rows of length at least $B/3$ as there, excluding near equality between the offset error and half the step. Then the crossing polynomial is either
$$
                    1+Z^b\quad\text{or}\quad
                    (1+Z^k)(1+Z^{b-k}),
$$
where $b$ has order three and $k\ne0,b$. Terms that coincide cancel. Besides zero there is at most one surviving position of order three, since $k=2b$ gives $k=b-k$. At most one can have order five, since two such terms cannot sum to $b$. Every other nonzero position has odd order with totient at least six. The union bound gives probability at most
$$
                           1/2+1/4+1/6=11/12
$$
that the chosen subset sums include **any** other crossing. This also bounds the simpler cases.

When forcing inertia, exclude rows for which the copy shifted by $6mi$ could cross any boundary at any grid offset. Then $6mi$ would have to lie within $O(B)$ of one of at most four fixed targets modulo $N/d$, one for each boundary relative to $Na_0$. Walking in steps of $6m$ excludes
$$
          O((1+mBd/N)(1+B/m))=O(N^{1/4}+N^{1/10})
$$
rows since $d^2\mid m$ and $N^{2/5}\le m\le 2\sqrt N$. This is negligible.

## 5. Counting independent signs

There are $N^{1/2-o(1)}$ retained unit rows and as many eligible positions $Y$ per row. Indeed $Y,Y+6i$ and, when needed, their translates by $6mi$ must be units. At three only one residue is forbidden, at larger primes at most four. The product of allowed proportions is $N^{-o(1)}$ and the inclusion-exclusion error is at most $5^{\omega(N)}=N^{o(1)}$. Each eligible entry survives with probability at least $1/12$. By averaging, **one common choice** of all shifts retains $N^{1-o(1)}$ incidences. No independence between entries is required.

The [composite column estimate](projected-rank.md#5-counting-columns-at-a-composite-modulus) applies with box size $20B$, since $|Y-Na_0|\le 20B$ in suitable lifts. Columns of multiplicity above $T$ contribute $O(B^2/T)$ incidences. Taking $T=N^\epsilon$ for arbitrarily small fixed $\epsilon>0$ gives at least $N^{1-\epsilon-o(1)}$ occupied columns. Divide by the row weight bound and subtract any rank loss in §3. Letting $\epsilon$ tend to zero proves (1).

The counting and averaging arguments are paper proofs. See [the finite checks](audit_common_failure.py) for the projection used here, and [CompositeLine.lean](CompositeLine.lean) for components of the column count. Ian Doxsee used Astra 6.3 extensively.

