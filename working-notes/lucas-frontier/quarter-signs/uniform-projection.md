# Descent over the unknown quadratic extension

[Two orbits](orbit-descent.md) · [Mask and digit notation](split-orbit.md) · [Earlier cubic comparison](cubic-transfer.md) · [Fixed-field proof](QuadraticLift.lean) · [Mask lemmas](UniformProjection.lean) · [Abstract audit](uniform-projection.py) · [Audit output](uniform-projection.txt)

**Paper criterion for a variable prime.** The comparison of *two* odd orbits has sometimes required a separate argument in the fixed field to rule out an unknown square class. We can leave that class unknown. Global division on the moving part survives adjoining its square root. At depth at least three, the remaining obstruction is a linear map on the possible twists. We can compute its columns one quadratic extension at a time. The rank of this map still needs proof in applications.

## 1. Lifting global division

Take $K=\mathbb Q(\zeta_p)^+$, an odd subgroup $H$ of order $h>1$ and $M=K^H$. Use $e=1+\sum_{u\in H}u$ on binary square classes and signatures. Let $S(K)$ denote square classes with all finite valuations even, $L$ their dyadic digit as in [orbit descent §2](orbit-descent.md), and $N$ their real signs. For two distinct orbits $H,kH$ keep the monic curve and the real adjacent-pair mismatch map $P$ of [split orbits §4](split-orbit.md#4-allowing-ambiguity-in-the-projected-digit). Use the following downstairs hypothesis on a pair $x$ of classes in $eS(K)$:
$$
                       Lx=0,\quad PNx=0\quad\Longrightarrow\quad x=0. \tag{1}
$$
It follows for instance from full projected circular digit rank, or the combined test there. It places no bound on the dimension of the invariant class obstruction.

**Lifting lemma.** Let $M'/M$ be a totally real elementary abelian 2-extension unramified at finite primes. Put $K'=KM'$. Then (1) holds for $K'$ with the same $H$, and real comparisons imposed above every old embedding. The odd and power-of-two degrees give disjointness, and $H$ commutes with the sheet group $A=\operatorname{Gal}(K'/K)$. The same lifting statement holds for injectivity of the digit alone.

Proof. Pass up one quadratic step $E/F$ with involution $\tau$. A nonzero kernel would contain a nonzero fixed pair, by applying $1+\tau$ if necessary. Each fixed coordinate $x=[z]$ is a projected class. Write $\tau z/z=t^2$, so $N_{E/F}t=\pm1$. For each $u\in H$, $t/(ut)$ has norm one and equals $\tau a/a$ by Hilbert 90. Thus $(z/uz)/a^2$ belongs to $F$. Its class upstairs is $(1+u)x$. Summing over $u$ gives $ex=x$, so $x$ descends. Even valuations descend since $E/F$ is unramified. Project the downstairs class by $e$ to retain the same lift. The digit pulls back by injective residue field maps, and signs repeat above each real embedding. Hence the descended pair satisfies (1) downstairs, a contradiction. This proves the lemma by induction.

For the hyperelliptic Jacobian over $M'$, the pair ratios still have even valuations by the old argument over $K'$ and the two odd orbit norms still cancel. Consequently (1) still turns global points with zero dyadic Kummer digits into global doubles by [orbit descent §3](orbit-descent.md). It suffices to have verified (1) in the base field. No ordinary class number of the extension is needed.

## 2. Where the extension comes from

Assume the prime-conductor normalized factors $U_i$ of [projected collapse §1](projected-collapse.md) have even finite valuations and zero digit, and all ratios within each $H$-orbit are square. The latter follows from full projected digit rank, but must be checked separately under the weaker input (1). Fix a center with $m=v_2(t)\ge3$ and put $F_i=1-ta_i$. Ratios $F_i/F_j$ have the same classes as $U_i/U_j$ by the center formulas and the square ratios of $2-\eta_i$.

The product $w=\prod_{i\in H\cup kH}F_i$ lies in $M$ and represents the unknown comparison $[U_1/U_k]$ in $K$ by the odd orbit sizes. It has even valuations in $M$ by odd degree. It is square at every dyadic place since each $F_i$ is 1 modulo eight upstairs and local degrees are odd. Moreover $w$ is totally positive. Indeed the sign interval of $U_1$ or its complement is $H$-invariant by the within-orbit hypothesis, hence constant by the [power-sum argument](unit-defect-progress.md#initial-square-classes). This gives the same signs for all $U_i$. It follows that $M(\sqrt w)/M$ is totally real, unramified at finite places and split above two.

Let $V$ be any finite binary space of classes in $M$ with these three properties containing all possible $[w]$. One may take the entire such space by finiteness of the unit square classes and ideal class group. Use $M'=M(\sqrt V)$ and $A=V^\vee$. Now all ratios are squares in $K'$ and there is a point over $M'$ with $x=1/t$ and ordinate $t^{-h}\sqrt w$. At each dyadic place of $M$ choose one sheet as origin, labeling the others by $g\in A$. The branch bit over place $v$ is
$$
                          b_v+g([w]).
$$
Indeed translation by $g$ multiplies the ordinate by $(-1)^{g([w])}$, with the analytic branch defined downstairs. This step is specific to deep inputs.

## 3. Only a linear number of extra columns

Write $W$ for the space of local subsets modulo complements from [split orbits §2](split-orbit.md), and $y\in W$ for the everywhere-odd choice $H$. Its parity vector is all ones. Denote the local projected Kummer digit map on this space by $D$. For any field upstairs use the quotient observation
$$
        C_{K'}=L\{x\in(eS(K'))^2:PNx=0\}.
$$
A local digit pair gives an obstruction by reduction modulo $C_{K'}$. Assume the downstairs kernel $\{a\in W:Da\in C_K\}$ equals $\langle y\rangle$, the original synchronization hypothesis. No hypothesis on the rank upstairs is made.

A possible global half of the candidate point relative to $\infty^+$ gives $a\in W^A$ (here meaning functions $A\to W$) with $Da\in C_{K'}$ and subset parity $b_v+g([w])$. This is the first half in [split orbits §3](split-orbit.md), available by the lifting lemma. Digits are computed on each sheet separately since every dyadic place splits. The half of the small formal branch has zero digits.

**Constant descent.** For a constant digit tuple $l$ upstairs, $l\in C_{K'}$ iff $l\in C_K$ downstairs. A realizing pair is unique by (1), so is fixed by $A$. The fixed-coordinate descent in §1, applied one quadratic step at a time, brings the pair down. Restriction on square classes can have a kernel, but on the projected part this vanishes since the only quadratic kernel is generated by an $H$-fixed class. Thus the descended pair remains invariant under the residual group. The converse follows by pullback. This argument works over any intermediate field.

The upstairs kernel contains no nonzero everywhere-even subset tuple. Otherwise this stable binary space contains a nonzero invariant by successive fixed spaces of commuting involutions, contradicting constant descent. For each $s\in A$ the tuple
$$
                a(g+s)+a(g)+s([w])y
$$
is everywhere even and belongs to the kernel. Therefore $a(g)=a(0)+g([w])y$.

Define
$$
 \Omega(u)=[(g(u)Dy)_{g\in A}]\pmod{C_{K'}+\operatorname{diag}D(W)}.
$$
The previous paragraph proves $\Omega([w])=0$. Thus injectivity forces the missing comparison to be square. Changing sheet origins adds a diagonal digit of a place-by-place choice between zero and $y$, so does not affect this map. Injectivity also implies the entire upstairs kernel is diagonal $\langle y\rangle$. Indeed if the quotient by that line were nonzero, it would contain a nonzero fixed class, whose representative has every translate differing by a constant multiple of $y$. The multiples form a homomorphism on $A$, giving exactly the affine shape above. Injectivity and constant descent exclude this.

**Column implementation.** For a basis class $u$ use just $K_u=K(\sqrt u)$ and the digit tuple $(0,Dy)$ in the two sheets. If it lies in $C_{K_u}$, its unique realizing pair has zero mismatches and can be recorded as a zero column. More generally we need to compare columns in a common space. With full projected digit rank downstairs, the digit on $eS(K')$ is bijective. Injectivity follows from §1, and surjectivity follows since the projected unit square classes have dimension $[K':\mathbb Q]-[M':\mathbb Q]$ by Dirichlet and odd averaging, equal to the projected digit dimension. Thus recover the signs of the unique class pair with digits $(0,Dy)$, **without** requiring zero mismatch. Its mismatch word is identical on the two real sheets, since the sum under the involution has the diagonal digits of the global choice $y$. Store this single downstairs word modulo the downstairs mismatch image of $W$. These columns represent $\Omega$ for the purpose of testing linear relations: pulling everything up repeats each word, and any sum of the input digit columns is the tuple for the sum of the classes. Only one quadratic extension per basis element is used. This shortcut requires full projected digit rank, not just (1).

## 4. Scope

An injective test returns us to the original two-orbit argument, including its terminal test. Even without injectivity one can stack the conditions from different pairs on the same unknowns. For example the class of $U_1$ comes from $v=N_{K/M}U_1$ by the within-orbit condition and odd order, so for every chosen $k$ one must have $\Omega_k((1+k)[v])=0$. Only the differences need belong to $V$. Injectivity on all of $V$ is stronger than necessary.

The calculation replaces an initial cross-orbit equality by a linear obstruction. It gives no general lower bound on that rank. Producing basis classes and recovering signs in the quadratic fields can remain expensive, and the original shallow, unit projection and terminal tests are separate requirements. The script tests the abstract mask argument on small binary systems including singular cases. It does not verify the number field hypotheses, and no new individual Lucas index is claimed.
