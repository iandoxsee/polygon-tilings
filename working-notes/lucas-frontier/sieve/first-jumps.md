# A square-root lower bound from the first change of sign

**Proof draft for independent review.** Use coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Failure at $n$ means no prime outside $P^2-4Q$ occurs for the first time at this positive index with odd valuation.

Write $K_n=\mathbb Q(\zeta_n+\zeta_n^{-1})$. Let $\delta(n)$ be the codimension over $\mathbb F_2$ of the signatures of the units of $K_n$ in the space of all signs. Negative signs are ones.

**Proposed theorem.** If $Q\not\equiv2\pmod4$, a failure at any sufficiently large index requires
$$
  \delta(n)\ \gg_{P,Q}\ \frac{\varphi(n)}{\sqrt n}. \tag{1}
$$
The narrow ideal class group of $K_n$ then has 2-rank at least the same lower bound. Neither estimate restricts the prime factors or their exponents. For example, $\delta(n)=O(n^{0.49})$ along a family suffices for eventual witnesses there. An upper bound on the codimension for any smaller supply of units also suffices.

For $Q\equiv2\pmod4$ the same estimates hold at a **simultaneous failure of two distinct fixed normalized pairs** $(|P|,Q)$ in that family, with constants depending on both. For a single such sequence and a fixed prime $r$, a failure with $r^2\mid n$ gives (1) at $n/r$ by [sampling](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). These are different quantifiers from Granville's [question in §7](https://arxiv.org/abs/1212.6306). We do not know a general upper bound of smaller order.

**Idea.** Failure supplies an interval of negative signs. Look at its translates by small integers $a$. The first jump comes at position $\beta n/a$. Evaluating just after successive first jumps makes a triangular matrix. Both the multipliers and the evaluation positions have to be units modulo $n$. An elementary second-moment estimate finds enough of both, even if $n$ has many small prime factors.

![The first changes of sign make a triangular matrix.](first-jumps.svg)

## 1. Sign vectors supplied by a failure

Write $G=(\mathbb Z/n)^\times/\{\pm1\}$ and $U$ for the space of unit signatures. By [the arithmetic comparison](sparse-signatures.md#2-the-arithmetic-test), at a failure in the first case, or a simultaneous failure in the second, there is a function $F$ on the circle, symmetric under negation, and a subgroup $J\subseteq G$ such that
$$
  j\longmapsto F(ahj/n)+F(aj/n)
$$
belongs to $U^\perp$ for every $a\in G$, $h\in J$. The subgroup is either $G$ or inertia above the largest odd prime $q$ of $n$, with $n=q^e m$ and $m\le q+1$. In the latter case the orbits on $G$ are the fibers of reduction modulo $m$ up to sign.

In the first case let $x=\arccos(|P|/(2\sqrt Q))/\pi$. The signs are the prefix through $x$ plus a constant or a reference prefix through $1/3$ or $1/6$, interpreted on the positive half of the circle. The cutoff $x$ is irrational. In the second case use the two distinct irrational cutoffs of the two sequences. We may remove a constant from $F$. Thus for some fixed $0<\beta<\beta'\le1/2$ we have
$$
 F(t)=0\ (0<t<\beta),\qquad F(t)=1\ (\beta<t<\beta').
$$
Only these two intervals are needed.

## 2. Why a possible old prime costs at most one dimension

Put $M=\sqrt n$, $c=\beta/16$. Write $v_a(j)=F(aj/n)$ for integers $1\le a\le2cM$ prime to $n$. If $J=G$, all differences of these vectors belong to $U^\perp$. Hence $\dim U^\perp\ge \dim\langle v_a\rangle-1$.

In the inertia case $J$ is cyclic, being a quotient of the units modulo an odd prime power. For a generator $h$, the map $v\mapsto(1+h)v$ sends the span into $U^\perp$. Its kernel consists of vectors constant on each orbit. But all $v_a$ vanish for every unit $1\le j\le4M$ since $aj/n\le8c<\beta$. Every orbit meets this segment. Indeed $m^2\le n+m$ since $m\le q+1$, hence $m\le2M$. Of two positive representatives $j,j+m$ of a unit modulo $m$, with $1\le j\le m$, at least one avoids $q$. Thus the map is injective on our span.

## 3. Gaps between coprime integers

Write $\rho=\varphi(n)/n$ and take the integer $H=\lceil 1000/\rho\rceil$. In any real interval of length comparable with $M$ the proportion of $u$ such that $(u,u+H]$ contains no integer coprime to $n$ is at most $1/1000+o(1)$. The estimate is uniform in the location. The comparison constants for the interval lengths may be fixed arbitrarily.

Indeed for a uniform integer $z$ in a consecutive interval of length $L\asymp M$ put $S(z)=\sum_{i=1}^H[(z+i,n)=1]$. The single and pair averages are $\rho$ and
$$
 C(d)=\prod_{\ell\mid n}\left(1-\frac{2-[\ell\mid d]}{\ell}\right)
$$
at spacing $d>0$, up to $O(3^{\omega(n)}/L)$ by inclusion-exclusion. Here $\ell$ runs over primes and $\omega(n)$ counts distinct primes. Expand $C(d)=\sum_{b\mid\operatorname{rad}n}c_b[b\mid d]$ with $c_b\ge0$. Averaging a complete period gives $\sum c_b/b=\rho^2$. Since $\sum_{1\le d<H,\,b\mid d}(H-d)\le H^2/(2b)$, we get
$$
 \mathbb E(S-H\rho)^2\le H\rho+O(H^2 3^{\omega(n)}/L).
$$
The error tends to zero since $3^{\omega(n)},1/\rho=n^{o(1)}$, already by comparing the product of distinct primes with $\omega(n)!$. The result follows by dividing by $(H\rho)^2$. Passing from $z$ to $\lfloor u\rfloor$ costs at most two partial cells.

## 4. A triangular submatrix

Let $u$ range over $[cM,3cM/2]$. Apply §3 at both $u$ and $t(u)=\beta n/u$. The latter image also has length comparable with $M$, and the ratio of the largest to smallest derivative magnitude is $9/4$. Thus for all large $n$ at least half the $u$ admit integers $a,j$ prime to $n$ with
$$
 u<a\le u+H,\qquad t(u)<j\le t(u)+H.
$$
Choose $\gg M/H$ such points in increasing order, at mutual distances at least $3H$. For instance a maximal separated set covers the good set by intervals of length $6H$. Write the corresponding pairs as $(a_i,j_i)$.

Since $H=o(M)$, $a_i\le2cM$ and $\beta<a_i j_i/n\le\beta+O(H/M)<\beta'$. For $r<i$ one has $a_r\le u_i-2H$ and $t(a_r)>t(u_i)+H$ since $|t'|>1$ in this range. Therefore $v_{a_i}(j_i)=1$ and $v_{a_r}(j_i)=0$ for $r<i$. The rank is at least the number of chosen points, which is $\gg \rho M$. This and §2 prove (1).

Finally the sign space modulo the signatures of units injects into the narrow class group as the kernel of the map to the ordinary class group, by weak approximation and the definitions. This is an elementary abelian 2-subgroup, so its dimension is at most the 2-rank of the narrow class group. For this inference use all units in (1).

**Status.** This is a paper proof pending independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research and checks.

The [sample checks](audit_first_jumps.py) test the complete-period variance calculation in 1,272 cases and 1,001 triangular matrices. In the diagram only the first jump is relevant. Take the positive interval from $1/5$ to $1/2$.
