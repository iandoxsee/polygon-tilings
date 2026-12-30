# A short kernel of unit digits is enough at infinity

**Proof draft for independent review.** Use the [one-unit notation and proof](one-unit.md) with conductor $n$ replacing $p$. Assume $n$ is a prime at least 17 or $n=pq$ with primes $13\le p<q$ and $q\not\equiv\pm1\bmod p$. In the latter case the theorem also works if this congruence restriction is replaced by the assumption that $q$ does not divide the relevant homogeneous cyclotomic factor at the sampled index.

Let $K=\mathbb Q(\zeta_n+\zeta_n^{-1})$, $d=\varphi(n)/2$ and $\eta_i=\zeta_n^i+\zeta_n^{-i}$. Assume two is inert, and the digit and sign pairs $(L,N)$ of the real circular units have rank $d$. Write $k=d-\operatorname{rank} L$ on those units. Suppose
$$
 k=0\quad\text{or}\quad n>48\cdot2^k.
$$
Then under the same Lucas hypotheses as in the one-unit proof there is a witness at every $m$ with odd radical $n$ for which
$$
 \frac{m}{\gcd(2,m)n}\,v_2(Q)\ \ge\ 3.
$$
Here odd radical means the product of the distinct odd prime factors. The reduction to the sampled indices $n,2n$ with $8\mid Q$ is unchanged. These are sufficient conditions. They do not ensure a rank bound or inertness for arbitrary conductors.

For example at [299](check_short_kernel.py) the order of two modulo sign is 132, the joint rank is 132 and the digit rank is 130. Here $k=2$ and $299>48\cdot 4$. Thus the class of conductors includes composites even with deficient digit rank.

![At conductor 299 two zero signs propagate around the entire doubling cycle](short-kernel.svg)

## A propagation lemma for real signs

As in the prime and [composite calculation](composite-halves.md), the combined rank implies odd class number and determines every square class of even valuations from its digit and sign. The space $M$ of real sign vectors of such classes with zero digit has dimension $k$. It is invariant under doubling indices since the digit map is equivariant. Doubling is a single cycle on the real embeddings by inertness.

A vector in $M$ zero on $k$ successive positions of that cycle vanishes identically. Indeed the characteristic polynomial of the cyclic shift on $M$ gives a monic recurrence of length $k$ by Cayley–Hamilton. The analogous result for a constant block of length $k+1$ follows by adjoining the constant vector. This reasoning uses no squarefreeness assumption beyond the rank input.

## The initial square class

At a failure put $D_i=P^2-2Q-sQ\eta_i$ with $s=\pm1$ at the respective base. Then $L(D_i)=0$. In the prime case use $D_i(\eta_i-2)^e$ instead to remove the parity $e$ over $n$. This keeps digit zero since $2+\eta_i$ is square. For $n=pq$, every valuation is already even. A divisor above an index prime $\ell$ would require $n/\ell\mid\ell\pm1$ by the Frobenius action on the trace, which is excluded for $\ell=p$ and excluded by hypothesis for $q$.

The real signs of the adjusted $D_1$ form a prefix or suffix in increasing $x=j/n\in(0,1/2)$, where indices are coprime to $n$. If $k>0$, take the two blocks of length $k+1$ given by doubling first $j=1$, then a unit $j$ within 2 of $n/3$. Such a unit exists since among three consecutive integers at most two can be excluded by the prime factors. The first block is in $(0,1/48)$, while the second stays within $2^{k+1}/n<1/24$ of $1/3$ after folding modulo sign. At least one block is constant. The propagation lemma shows the signs are constant everywhere. This is automatic if $k=0$.

All conjugates thus represent the same square class, since their adjusted digits vanish and the signs agree. Removing the adjustment preserves this property by the square ratios of $2-\eta_i$. It follows that the quartet $(1,5,7,11)$ gives a point on the same untwisted curve as in the one-unit argument.

## Global halves

The root differences $r,t,r-t$ on that curve have valuation two at the unique place over $n$ for prime $n$ and are units elsewhere. For $n=pq$ they are units everywhere. In fact the factors $\eta_i-\eta_j$ use exponents $i\pm j$ which are nonzero, even and at most 18 in absolute value, hence coprime to $n$. Thus each Kummer coordinate has even valuations at all finite places.

Consider a formal point with zero digits. All three real Kummer sign vectors lie in $M$. The case $k=0$ is immediate. For $k>0$ the root $t$ is smallest throughout the first $k$ positions of the block starting at 1, by the sign computation in [§1](one-unit.md#1-select-one-coordinate-at-the-real-embeddings). Its coordinate has positive sign there, hence everywhere by propagation.

Where $t>0$ one of the other two roots is smallest, so at least one of their coordinates has positive sign. The two signs agree since the third sign is positive and the product square. To obtain $k$ successive such positions, start at a unit $j$ within 2 of $n/12$. For $0\le l<k$, the distance of $4\cdot2^l j/n$ modulo one to $2^l/3$ is at most $8\cdot2^{k-1}/n<1/12$. Thus $\cos(8\pi\,2^l j/n)<0$. From
$$
 t=-32\sin^2(6\pi x)\sin^2(8\pi x)\cos(8\pi x)
$$
we get $t>0$ throughout this block. Propagation makes the remaining two signs positive everywhere. All three global classes are therefore square. The [halving argument](one-unit.md#4-producing-the-half) applies at arbitrary depth.

Finally the same trace contradiction applies at both sorts of conductor. In the prime case it is exactly [§3](one-unit.md#3-a-universal-trace-contradiction). For $n=pq$ the nonzero exponents in the expansions of $u^2,u^{10},u^{12},u^{14}$ are even and of absolute value at most 14, hence coprime to $n$. Each corresponding trace of $\eta_j$ is the reduction of $\mu(n)$, equal to one in characteristic two. The rational identities and the trace-zero Artin–Schreier term are unchanged. This gives the same contradiction.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and calculations. This extension has no Lean certification.
