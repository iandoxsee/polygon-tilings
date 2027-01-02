# What changes when a new prime enters the index?

[Two stress tests](paired-core.md) · [Collisions](geometry25.md) · [Earlier descent](inertia-reduction.md) · [Lean descent](OddCore.lean) · [Lean implications](RayCriterion.lean)

**Uniform paper theorem.** We give an exact criterion for the ordinary class obstruction in the odd-subgroup method. It applies to every odd squarefree composite conductor, without a class number, unit signature or splitting hypothesis. It distinguishes the parts of the computation that can be reused when appending a prime from those that genuinely change. This is one input to proving a Lucas witness. A nonzero obstruction to this method need not occur in any Lucas sequence.

## 1. The exact reduction

Let $N$ be odd, squarefree and composite, $K=\mathbb Q(\zeta_N)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $T$ the Sylow 2-subgroup, $L=K^T$, and $A=G/T$. Let $H$ be any odd-order subgroup of $G$. Put $e_H=1-|H|^{-1}\sum_{h\in H}h$ on 2-primary modules. This is the projection away from the $H$-invariants. Let $S$ be the squarefree product of all prime ideals of $L$ over $N$. Use ordinary class groups and the ray group with finite modulus $S$, with **no real places** in the modulus. Write $X(K)$ for the binary space of square classes giving extensions unramified at all finite places and split at all real places.

**Theorem.** Restriction gives an isomorphism
$$
 e_H\operatorname{Hom}(\mathrm{Cl}_S(L),\mathbb F_2)
 \ \simeq\ (e_H X(K))^T .
$$
In particular $e_H X(K)=0$ if and only if **both** of the following hold.

1. The $e_H$ component of the 2-primary part of $\mathrm{Cl}(L)$ vanishes.
2. Unit residue characters surject simultaneously onto
$$
 e_H\bigoplus_{\mathfrak p\mid S}\kappa(\mathfrak p)^\times/
                           \kappa(\mathfrak p)^{\times2}.
$$

No full unit signature test is needed for the equivalence.

**Proof.** By class field theory and quadratic Kummer theory the group on the left before projection consists of totally positive square classes unramified outside $S$. At the odd primes allowed to ramify the quadratic conductor exponent is at most one. At each $p\mid N$ inertia in $K$ has order $p-1$, since the complementary conductor is greater than two and complex conjugation does not belong to the inertia subgroup upstairs in the full cyclotomic field. The ramification index in $K/L$ contains its full even part. Consequently a downstairs class has even valuations over $S$ after extension to $K$, and is unramified there. Outside $S$ unramified extensions remain unramified after base change. Restriction has image in the $T$-invariants. Its kernel comes from quadratic subextensions of $K/L$. All those characters are invariant under $G$ by abelianity, hence the kernel disappears under $e_H$.

For surjectivity let $x=[w]$ be on the right. For each $\tau\in T$ choose $b_\tau$ with $b_\tau^2=\tau w/w$. For any $h\in H$ the signs cancel in $b_\tau/hb_\tau$, which gives a multiplicative cocycle. By Hilbert 90 there is an $a\ne0$ with
$$
            y=(w/hw)a^2\in L^\times .
$$
This step for arbitrary finite faithful field actions is proved in [OddCore.descend](OddCore.lean), including the sum proof of Hilbert 90. Positivity descends since the fields are totally real. If the quadratic class of $y$ ramified at a prime away from $S$, it would remain ramified in the unramified local extension to $K$. Thus $x-hx$ lies in the restriction image. Summing over $H$ gives $x$ since $|H|$ is odd and its sum kills $x$. Project the downstairs representative by $e_H$ to finish. See [reassemble](RayCriterion.lean).

A nonzero binary space stable under $T$ has a nonzero fixed vector, by successively taking kernels of the commuting nilpotent operators $1+\tau$ for generators of $T$. See [fixed_test](InertiaReduction.lean). The finite moving ray group has no nontrivial quadratic character exactly when its 2-primary part vanishes. Here taking the dual reverses the character and preserves the moving projector. Use the exact sequence
$$
 \mathcal O_L^\times\longrightarrow(\mathcal O_L/S)^\times
       \longrightarrow\mathrm{Cl}_S(L)\longrightarrow\mathrm{Cl}(L)
       \longrightarrow 1 .
$$
First take the image of the units, then the 2-primary parts of the finite groups and apply the odd projector. These operations on the finite sequence are exact. Surjectivity onto the moving residue 2-group is equivalent to surjectivity modulo doubles, by finiteness. This proves the two conditions. In particular the argument does not presume left exactness of reduction modulo two. [ray_exact](RayCriterion.lean) checks the abstract exact-sequence step.

## 2. One rule for adding *any* new prime

Extend scalars to the algebraic closure of $\mathbb F_2$ and fix a character $\chi$ of $A$ nontrivial on $H$. Let $F_\chi=L^{\ker\chi}$, a cyclic odd-degree field. The relevant integer is
$$
 m_N(\chi)=\#\{p\mid N:\ p\text{ splits completely in } F_\chi\}.
$$
Primes ramified in that field do not count. In terms of the primitive character of conductor $f$, the test is $p\nmid f$ and $\chi(p)=1$.

* The old ordinary-class check depends only on $F_\chi$. Norm and extension identify the 2-primary classes there with the $\ker\chi$-invariants in $L$ by odd degree.
* The source of the unit test has exactly **one** copy of $\chi$. Dirichlet gives the augmentation representation on the free unit lattice tensored with characteristic zero. At two use the character idempotents over a splitting unramified extension of $\mathbb Z_2$ for $A$. Their ranks are unchanged on reduction since $|A|$ is odd. The torsion signs are trivial as an $A$-module. Equivalently for the binary unit space the entire character is the regular one.
* The target contains exactly $m_N(\chi)$ copies. Indeed a residue bit is invariant under its decomposition group. The module for $p$ is the permutation module on primes over $p$, contributing one copy precisely when the decomposition group lies in $\ker\chi$.

Consequently the residue check is automatic for $m=0$. For $m=1$ it is one nonzero character projection. For $m\ge2$ it is impossible. This last assertion survives the addition of more primes. The elementary dimensional obstruction is illustrated in [two_copies](RayCriterion.lean).

The one-row check for $m=1$ can itself be run in $F_\chi$. The invariant units modulo squares are represented by norms by odd averaging. Each residue field extension to $L$ has odd degree, so the residue character of an extended unit is unchanged. The old places and their projections therefore remain valid when $N$ is enlarged by a prime $q$ and the same character is inflated to the new group. The odd fields are nested by restriction of Sylow subgroups. **For an old character adding $q$ increases $m$ by exactly $[q\text{ splits completely in }F_\chi]$.** New characters whose primitive conductors contain $q$ need their own input, and the subgroup actually used can change. This rule concerns the ordinary class test, not the remaining Lucas tests.

## 3. A barrier that persists to infinity

Fix an odd squarefree $N_0>1$ and let $L_0$ be the maximal odd-degree subfield of its real cyclotomic field. Enlarge to an odd squarefree multiple $N$ containing $s\ge2$ new primes $1\bmod N_0$. All $s$ split in every old cyclic field. For a subgroup $H$ upstairs whose image $H_0$ in $\operatorname{Gal}(L_0/\mathbb Q)$ is nontrivial,
$$
 \dim_{\mathbb F_2}(e_H X(K))^T
 \ \ge\ (s-1)\left([L_0:\mathbb Q]-[L_0:\mathbb Q]/|H_0|\right).
$$
Indeed the residue cokernel modulo squares has at least $s-1$ copies per active old character and is the reduction of a subgroup of the ray group. Binary rank of a subgroup of a finite abelian 2-group cannot exceed that of its parent, by counting elements killed by two. Sum over the old characters and use the theorem. No assumption on ordinary class numbers or on unit signatures is involved.

For example take $N_0=7$ and any two fresh primes $1\bmod7$. Already $29$ and $43$ work. There are at least two independent obstruction classes whenever $H$ acts nontrivially on the real cubic at 7. Those supplied by the cubic character pair are invisible even at two, since doubling generates that cubic group while the unique unramified quadratic bit at a dyadic place is fixed by the decomposition group. More precisely the local character module on places is a permutation module with no such cubic character. The lower bound on that character pair follows by applying its binary idempotent throughout the preceding rank argument.

Dirichlet gives infinitely many choices. In fact among squarefree multiples of fixed $N_0$ the condition of containing at least two such new primes holds with relative density one. For a finite list of them the events of divisibility on squarefree multiples are independent with probabilities $1/(q+1)$ by the squarefree Euler product. The probability of at most one is the product of $q/(q+1)$ times $1+\sum 1/q$, which tends to zero by divergence of the reciprocal sum in the progression. This is a density of **obstructions to reusing the old class test**, not a density of Lucas exceptions. It leaves open subgroups acting only on fresh factors and methods which retain the nonzero obstruction space.

## 4. Practical implication

The right target is the image of actual Kummer coordinates inside these spaces. A new prime can create a genuine unramified class. The class may still be inaccessible to a Lucas failure. [The 679 argument](paired-core.md) uses three auxiliary splitting primes to eliminate an actual two-dimensional space at the starting step, then iterates using a smaller subgroup that does not see this space. The [collision lemma](geometry25.md) couples two local coordinates before testing the possible signs. Neither technique currently controls every new character or every conductor.

The [existing uniform tail](price-review.md) already applies without specifying the prime support. The [prime attachment result](add-prime.md) has a fixed-sequence and progression restriction. The [density estimate](composite-density.md) permits arbitrary numbers of prime factors but deals with one local condition. These have different quantifiers.

The current GitHub review found the same revisions as the [earlier review](uniform-sources.md) of [OpenAI math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) and [Anthropic's Fermat project](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2). The latter's Hilbert 90 and Kummer work is methodologically related. The Lean sum proof here uses the independence of field automorphisms in Mathlib, following the argument of Mathlib's GroupCohomology/Hilbert90.lean. There is no new external import.

[Descent log](odd-core-checks.txt) · [Ray implications log](ray-checks.txt). The formal results are the field-element descent and abstract algebraic implications. Class field theory, the ray sequence for these fields, the multiplicity calculation and the density argument are mathematical proofs on paper.
