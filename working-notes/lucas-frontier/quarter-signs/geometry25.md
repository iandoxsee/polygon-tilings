# What collisions force in a two-orbit descent

[Arithmetic with unknown valuations](orbit-ambiguity.md) · [Orbit setup](orbit-descent.md) · [Code](geometry25.py) · [Output](geometry25.txt)

This paper lemma concerns **every** divisor class on the two-orbit Jacobian over the fixed field, in particular any global half used in the iteration. It does not give the initial comparison of Lucas factors needed to construct the curve point.

## The restriction

Use an odd squarefree composite conductor $N$, $K=\mathbb Q(\zeta_N)^+$, and $G=(\mathbb Z/N)^\times/\{\pm1\}$. Let $H\le G$ have odd order $h>1$, let $M=K^H$, and take $I=H\cup kH$ with $k\notin H$. Use the two-orbit model
$$
 y^2=\prod_{i\in I}(x-a_i)
$$
where $a_i=\eta_i=\zeta_N^i+\zeta_N^{-i}$ at infinity or $a_i=1/(\eta_i-c)$ for $c=\pm1,\pm2$. For a degree-zero divisor over $M$ moved away from the branch points and infinities, let $c_i$ denote its evaluations of $x-a_i$ in $K^\times/K^{\times2}$. Write $x_i=e_H c_i$ in square-class notation, $e_H=1+\sum_{j\in H}\sigma_j$. As in the [basic argument](orbit-descent.md), the rational infinity and moving lemma allow this choice for each class, and the unprojected evaluations are equivariant under $H$.

Fix $p\mid N$ and let $r$ be reduction modulo $N/p$ up to sign. Thus $\ker r$ is the inertia subgroup, and the decomposition group $D_p$ is $r^{-1}(\langle p\rangle)$. Write $v_p(x)$ for the vector of valuation parities over $p$, with Galois action by permutation.

1. If $r(k)\notin r(H)$ then $v_p(x_1)=v_p(x_k)=0$, even if several roots of either orbit coincide modulo $p$.
2. Otherwise take any $j\in H$ with $r(j)=r(k)$. Then **$x_k/(\sigma_j x_1)$ is a square at every place over $p$**. In particular $v_p(x_k)=\sigma_j v_p(x_1)$.
3. If $H\subseteq D_p$, all $x_i$ are squares locally above $p$ in either case.

The two independent projected valuation vectors of the [earlier paired test](orbit-ambiguity.md#4-global-halves-from-the-paired-test) can therefore be removed in case 1 and combined into a single projected vector in case 2. With $a=[G:D_p]$ and $b=[G:HD_p]$ the old allowance was $2(a-b)$ bits, since the $H$-invariants are constant on the $b$ orbits of primes. The new upper bound is $a-b$ in case 2 and zero in case 1. This never increases the ambiguity and does not require a class number hypothesis.

## Proof at arbitrary closed points

For a prime $\mathfrak p$ above $p$, the original traces have integral pairwise differences. Those differences have positive valuation exactly within the fibers of $r$. Indeed the reduced root of unity has order $N/p$, and two nonzero elements with the same trace $t+t^{-1}$ agree up to inversion. In a finite chart every $\eta_i-c$ has the same valuation at $\mathfrak p$. This follows by factoring into roots of unity and factors $1\pm\zeta_N^i$ or $1\pm\zeta_N^{3i}$, using the quotient of the latter by the former for $c=\pm1$. Each such factor has valuation independent of the unit label, by comparing geometric sums or cyclotomic conjugacy in the local prime-power subfield. Thus
$$
 a_i-a_j=(\eta_j-\eta_i)/((\eta_i-c)(\eta_j-c))
$$
in a finite chart differs in valuation from the original trace difference by a constant. Translate by one root and scale all roots and $x$ by one common nonzero element to make the roots integral, with equal residues exactly on the fibers of $r$. Scale $y$ by the corresponding $h$th power. This local normalization does not change the evaluations of the degree-zero divisor because the constant factors cancel.

Over $K_{\mathfrak p}$ base change the divisor and take one closed point at a time, in its own finite residue extension of the local field. If its abscissa has negative valuation, all linear factors have the same valuation. Otherwise the factors of positive valuation belong to at most one fiber. Their total valuation is even by the curve equation. Consequently the sum of parities in each fiber is zero up to a single common shift of **all** labels (in the negative-valuation case subtract the common parity). Passing to the norm multiplies valuations by the residue degree, preserving the assertion. Summing with the divisor coefficients gives one common shift for the entire divisor at $\mathfrak p$.

Put $T=H\cap\ker r$. In case 1 each fiber is a single $T$-orbit of odd size $|T|$. Since $T$ fixes $\mathfrak p$, equivariance makes the parities equal in that orbit. The shifted sum being zero implies each shifted parity is zero. Hence all label parities agree at each prime, so $e_H$ removes them.

In case 2 each fiber consists of two $T$-orbits and has even size. At every closed point, in a fiber away from its reduction all factors have the same leading term. Their product is square by the even count and Hensel at odd residue characteristic. This also holds for every fiber when the abscissa is nonintegral. The one remaining fiber, if present, has square product by division into the whole curve equation. Products of norms preserve these square relations. The local square-class group at $\mathfrak p$ has order four. Any odd-order subgroup of its field automorphisms acts trivially on it, because the unit-class line and the valuation quotient both have order two, so the possible action has order at most two. Thus each $T$-orbit gives a common local square class. Its odd length and the square product over the fiber make the two orbit classes equal. In particular $c_k=\sigma_j c_1$ locally at every such prime. Projecting preserves this identity. The same triviality of the local action gives case 3 immediately.

## Consequence for reciprocity

Suppose a single $j\in H$ gives the match in case 2 at all index primes except those in case 3. Put $z=x_k/(\sigma_j x_1)$. For each $S$-unit $u$ supported on primes of $K$ over $N$, one may add the binary linear equation
$$
 s(z)\cdot s(u)=\operatorname{Tr}_{(\mathcal O_K/2)/\mathbb F_2}(L(z)L(u)).
$$
This is [the same reciprocity formula](orbit-ambiguity.md#2-reciprocity-with-extra-variables) with no odd contributions. Indeed $z$ is locally square at every place in the support, and has even valuations at all odd places outside it. Individual probes may also be used for different choices of $j$ when their support is restricted accordingly. Case 1 by itself only forces even valuations and does not justify those extra probes.

## Stress tests

The [script](geometry25.py) works directly with the quotient groups. The last column bounds free projected valuation bits before imposing unit or real sign relations.

| $N$ | Generator of $H$ | $k$ | Only prime moved by $H$ | Match at this prime | Old to new |
|---:|---:|---:|---:|---:|---:|
|679|326|62|97|1|4 to 2|
|903|64|2|7|127|12 to 6|
|903|64|209|7|none|12 to 0|
|903|79|130|43|80|8 to 4|
|903|209|130|3|none|8 to 0|

These are restrictions for the Jacobian test, independent of whether the chosen $k$ passes the initial Lucas comparison and the remaining local tests. In particular a zero in the final column does not certify the Lucas conclusion by itself.

For the first row the only collisions that matter are pairs at 97, so the local square-product argument applies directly. For the last row all six roots are distinct after normalization at 3, giving the ordinary good-place parity argument.

## Choosing a second orbit uniformly

For a subgroup $H\le J\le G$, let $I_p=\ker r_p$ and let $S$ be the set of $p\mid N$ at which $H$ moves primes. Among choices $k\in J$, every $k$ outside
$$
 H\ \cup\ \bigcup_{p\in S} H(J\cap I_p)
$$
gives a distinct second orbit and eliminates **all** index-prime valuation unknowns. For $S\ne\varnothing$ a sufficient condition for such a choice is
$$
 \sum_{p\in S} \frac{|r_p(H)|}{|r_p(J)|}<1,
$$
since each summand is the relative size of that forbidden subgroup. When $S=\varnothing$ one needs only $J\ne H$.

In particular let $P$ denote the largest prime of $N$ and $A=\varphi(N/P)$. Among all $k\in G$, the fraction excluded by this test is at most
$$
 \frac{2h(1+\log_2 A)}{A}.
$$
Indeed $|r_p(G)|=\varphi(N/p)/2\ge A/2$ by surjectivity, and $A\ge2^{\omega(N)-1}$. The same bound covers $S=\varnothing$ since $|H|/|G|=2h/\varphi(N)$. Thus the proportion of satisfactory choices tends to one along any family with bounded $h$ and $N/P\to\infty$. The explicit bound is on removal of these valuation unknowns only. It does not guarantee initial comparison, full paired rank, class-group control or success of the local signs. In particular it gives no decay for $N=7P$.

[Lean statements](geometry25.lean) · [Kernel replay](geometry25-checks.txt). The four lemmas verify the last-cluster sum, passage through arbitrary additive norm maps, odd-fiber cancellation and paired equality. The valuation and local square inputs, Hensel argument, arithmetic of decomposition groups and counting bound are on paper. Compile with Lean 4.34.1 using the built dependencies of OrbitDescent, then run leanchecker on geometry25. Run the accompanying Python script with assertions enabled and SymPy installed.
