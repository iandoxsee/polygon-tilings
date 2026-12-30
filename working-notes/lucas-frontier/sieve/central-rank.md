# Testing the central obstruction in arbitrary binary rank

**Proof draft.** Let $N$ be odd and squarefree, let $K=\mathbb Q(\zeta_N)^+$, and let $k$ be the maximal subfield of 2-power degree. Write $G=\operatorname{Gal}(k/\mathbb Q)$ and $V=G/2G$. One can generalize the [single radical test](twelve.md) by combining inertia constraints with several radicals. This tests one class-group dependency of the two-orbit proof. It requires reduction to $k$ first.

For each $p\mid N$ let $I_p,D_p\subset V$ be the images of inertia and decomposition. Compute the vector space
$$
 \mathcal A=\{B:V\times V\to\mathbb F_2\ \text{alternating bilinear}: B(I_p,D_p)=0 \text{ for all } p\mid N\}.
$$

**Criterion.** If $\mathcal A=0$, $k$ has odd ordinary class number. More generally, suppose $a_1,\ldots,a_s\in k^\times$ are such that $k(\sqrt{a_i})/\mathbb Q$ is Galois, unramified outside $2N$ at finite places, and their commutator forms on $V$ are linearly independent and span a space containing $\mathcal A$. Take primes $l_j\equiv1\bmod 8N$. At each $l_j$, let $M_{ji}$ be zero if $a_i$ is a local square above $l_j$ and one otherwise. If $M$ has full column rank, an everywhere-unramified quadratic character of $k$ splitting over all $l_j$ must be trivial.

To prove this, suppose there is such a nontrivial character, using no primes in the zero-space case. The group action on the corresponding nonzero square classes gives a fixed class as in [§3](twelve.md#3-a-central-quadratic-extension-test). Write $E=k(\sqrt v)$ for its field. Thus $E/\mathbb Q$ is Galois, with central kernel of order two. Its commutator is a nonzero alternating form on $V$. If it vanished, $E$ would be a totally real abelian extension of conductor dividing $N$, contradicting odd $[K:k]$.

At each odd ramified prime the inertia subgroup upstairs maps injectively onto inertia downstairs since $E/k$ is unramified. A commutator of inertia and decomposition belongs to inertia by normality, and its projection is trivial because $G$ is abelian. This gives exactly the vanishing conditions of $\mathcal A$. If $\mathcal A=0$, this is already a contradiction. The assertion on class numbers then follows from the Hilbert class field correspondence for ordinary ideal classes.

Otherwise write the nonzero form as a combination of those for $a_i$. For the corresponding product $a$, commutators cancel on $\sqrt{va}$, so $k(\sqrt{va})/\mathbb Q$ is abelian. Its conductor divides $8N$ by tame odd ramification and inertia of exponent at most two over two. Thus $a$ splits above every $l_j$, contradicting the rank of $M$. Here the local square bit of a product is the sum of the bits because at $l_j$ the classes are unramified, and the local bits for each factor are independent of the place by normality.

For example, in dimension two any prime with nonzero inertia image and full decomposition image forces $\mathcal A=0$. For a pair of odd primes $p,h\equiv1\bmod4$ making up $N$, this occurs when $h$ is a quadratic nonresidue modulo $p$. Indeed inertia at $h$ acts on $\sqrt h$ while Frobenius at $h$ reverses $\sqrt p$. When the pair are quadratic residues and an explicit norm equation is available, the radical $A+B\sqrt p$ of norm $h$ gives a nonzero commutator as in the earlier proof.

An even simpler case is dimension at most one, when the space of alternating forms itself vanishes. In particular the 2-power subfield at any single prime conductor contributes no such obstruction. This says nothing about nontrivial odd-group components in the full field, the unit ranks required to reduce to the smaller field, or the local descent on the curve.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with this proof draft. It has no Lean certification.
