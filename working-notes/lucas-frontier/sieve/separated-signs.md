# A uniform sampled theorem with no comparison of prime sizes

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$. For $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$, a witness at $n$ is a prime outside $P^2-4Q$ first dividing the sequence at that positive index and occurring there to odd order.

**Proposed theorem.** Fix $k\ge2$ and $B_0\ge1$. Let $m$ be odd squarefree with $k$ prime factors and largest prime $q$. For every $p\mid m$ write $e_p$ for the odd part of $p-1$. Suppose one can choose $b_p\mid e_p$ with $b_p\le B_0$ such that a **single** integer $j\ge0$ satisfies
$$
             2^j\equiv-1\bmod(e_p/b_p)\qquad(p\mid m).
$$
Allow modulus one. For all sufficiently large $m$ depending only on $k,B_0$, there is a witness at **every**
$$
                    n=2^c\prod_{p\mid m}p^{a_p}
                 \qquad(c\ge0,\ a_p\ge1).
$$
Equivalently both $m$ and $2m$ work for all [supported sampling strides](sample-boundary.md). The threshold is effective. It is independent of the coefficients and exponents. There is no lower bound on the smallest prime, no comparison of $q$ with the product of the others, and no requirement that divisor steps be distinct modulo $q$.

For example take any three distinct odd primes each of the form $2^a u+1$ with $u$ prime and $u\equiv3\bmod8$. The product of the three odd numbers $(u-1)/2$ is a common exponent by Euler's criterion. All sufficiently large such radicals qualify with $B_0=1$. This example makes no assertion about the supply of such primes.

The [earlier self-pairing argument](self-pairing.md) gives an eventual result at bounded cost for one fixed sequence. Here the conclusion is simultaneous in the original coefficients, using the special coefficient class above. We do not know how to remove the simultaneous congruences with bounded $b_p$.

**Idea.** A missing witness forces a short sum of copies of one interval to have even overlap everywhere. Shift all copies a little. At one boundary there are positions where no other term changes. Small primes can make some boundaries move together, so the [grid proof](separated-grid.md) keeps track of residues at those primes separately.

![One boundary keeps positions where no other term changes.](separated-grid.svg)

## 1. Just one possible old prime

Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots, the [squarefree result](squarefree-complete.md) for $m,2m$ and the [stride-two result](four-complex.md) for $4m$. Henceforth suppose $P^2<4Q$, our index is outside those cases, and no witness exists. Take $m>30$.

In $K_v=\mathbb Q(\zeta_v+\zeta_v^{-1})$ put
$$
 Z=\operatorname{Norm}_{K_n/K_m}\big(P^2-2Q-Q(\zeta_n+\zeta_n^{-1})\big).
$$
We record three inputs to Hilbert reciprocity.

* The top element is a unit at two. Its norm to the rationals is the homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$ for the two roots $\alpha,\beta$. All odd valuations upstairs are even except possibly at one degree-one place above $q$. Indeed a prime dividing $C_n$ avoids $Q$ and the reduced ratio has order $n$ with the characteristic power removed. An odd prime dividing $n$ other than $q$ is too small since the order would be divisible by $q$ and divide that prime plus or minus one. Any other divisor gives a witness unless its valuation is even. The equation for the root sum determines a unique degree-one place at a norm divisor. See [the order argument](compression.md#arithmetic-inputs).
* $Z$ is one modulo four. For $n=N,2N$ with $N$ odd, remove a repeated odd prime in $N$, writing the root sum at $2N$ as a conjugate of the negative of the root sum at $N$. At $4\mid n$ remove one prime factor in $n/(4m)>1$. In both cases the first relative trace of the root sum vanishes, since the lifts through the removed prime are all primitive. Expanding the norm modulo four leaves just the constant term since $2\mid Q$ and $P^2-2Q\equiv1\bmod4$.
* For every unit $b$ modulo $m$ equal to one modulo $m/q$, the automorphism $\sigma_b$ lifts to inertia at $q$ upstairs by acting only on the $q$-power roots. Thus $D=\sigma_b Z/Z$ has even valuations at every odd place. At two it and every conjugate are units congruent to one modulo four. Hence $D$ pairs trivially with every conjugate at every finite place, by the odd-place formula and the split or unramified dyadic quadratic algebra.

## 2. A short sum of interval indicators

Let $U=(\mathbb Z/m)^\times$, $G=U/\{\pm1\}$. Hilbert reciprocity gives $vv^*=0$ in $\mathbb F_2[G]$ for the vector of negative signs of $D$, where star inverts group elements. This is just the parity of simultaneous negatives at every translate.

Let $s$ be the smallest power of two at least $2k$. In each prime coordinate take the subgroup of order $b_p\gcd(2s,p-1)$ and write $A\le U$ for their product. Then $2^k\le d=|A|\le(2sB_0)^k$. We claim that $v$ sums to zero on each coset of the image of $A$ in $G$.

First quotient out the odd subgroups of orders $b_p$. By hypothesis the odd exponent in the remaining group admits inversion by one Frobenius power. On this quotient [the truncated polynomial argument](self-pairing.md#2-multiple-cyclic-factors) shows that $v$ vanishes after summing over the subgroup killed by $s$ in the 2-part, since its rank is at most $k$. In brief, after evaluation at each odd character the cyclic 2-factors of orders $m_i$ give truncated variables of weights $1/m_i$. A lowest part of weight below $1/2$ would give a nonzero product with its star of weight below one, unaffected by truncation. Killing the $s$-torsion leaves only terms of weight strictly below $1/2$. Thus nothing survives. Every element killed by $s$ modulo simultaneous negation lifts on the 2-part to an element killed by $2s$, so the image of $A$ is large enough.

The signs of $Z$ are, up to a constant and a common rescaling of the argument, the centered interval $f(x)=[|x|_m\le K]$ on the units, where $0\le K\le(m-1)/2$. For $n=N,2N$ this is the [ordinary fold](sign-fibers.md#1-projecting-a-self-pairing) of the original cutoff. For $4\mid n$ it is the [odd-position fold](full-quarter.md#1-what-is-visible-at-conductor-four) **before** projecting to $q$. Indeed the pairs in the odd half block correspond under $j=m-2y$ to the complement of a centered interval on $G$. Complete $2m$ blocks contribute even parity on each pair. A complement cancels in the conjugate difference.

Thus for every $x\in U$ and every $b\equiv1\bmod m/q$ in $U$,
$$
           \sum_{a\in A/\{\pm1\}} f(ax)=\sum_{a\in A/\{\pm1\}} f(bax)\pmod2 .
$$
Put $L=1000(d+k)(k+1)$. By [the grid lemma](separated-grid.md), if $q>L^{kr}$ with $r=b_q\gcd(2s,q-1)$, this forces $K=0$ or $(m-1)/2$. We may use this lemma since $A$ contains the independent sign changes at every prime. Its proof does not assume the primes are comparable.

## 3. Why these two cutoffs suffice

In either case the sign of $Z$ is constant. The norm to $K_q$ therefore has no negative signs since $[K_m:K_q]=\varphi(m/q)$ is even. The [lower sine-unit comparison](mixed_rigidity.md#1-a-mask-with-two-intervals) forces the exceptional valuation above $q$ to be even. Indeed use an odd multiplier nonsquare modulo $q$. The finite symbol at the only possible odd place is the Legendre symbol of that multiplier raised to the valuation. The dyadic symbols are one since $Z$ is one modulo four, and the real product is positive. So $C_n$ is a signed square.

If every odd prime repeats, [the square exclusion](squareful.md) finishes. Otherwise the [inverse-slope bounds](reflection-bound.md#1-what-this-proves-for-lucas-sequences) apply. For $c\le1$ the two values of $K$ give exactly the end or midpoint hypotheses there. For $c\ge2$ they allow the original cutoff to be placed at a multiple of $m$. An odd multiple contradicts [the transposed quarter lemma](sampled-quarter.md#2-why-an-odd-multiple-of-m-is-impossible) at conductor $4m$. The even multiple gives case (M) of the inverse-slope bounds.

In detail let $S$ be the product of odd primes occurring once and $v$ its largest prime. Those bounds give $m\le S^3$ and
$$
             \sqrt v \le 256\cdot3^k(3+2\log v)^{2^{k+1}} .
$$
For fixed $k$ this bounds $v$ effectively, hence also $m\le v^{3k}$. Taking $m$ beyond this bound and the grid bound proves the claim. The estimate is very large. For two odd primes the dominant-singleton and repeated-prime arguments of the linked proof already finish after the grid step when $q\ge7$.

## 4. A case outside both of the simpler tests

Let
$$
 p_1=14\cdot3^{145}+1,\qquad p_2=2\cdot3^{320}+1,\qquad
 q=14\cdot3^{390}+1.
$$
These are primes. For each candidate $v=c\cdot3^a+1$, the [arithmetic check](audit_separated_grid.py) verifies $2^{v-1}\equiv1\bmod v$ and $\gcd(2^{(v-1)/3}-1,v)=1$. Thus the order of two modulo each prime divisor of $v$ is divisible by $3^a>\sqrt v$. This proves primality.

Here $q<p_1p_2$ and no power of two gives $-1$ modulo the odd part of $q-1$, since two has order three modulo seven. Discard the factors $7,1,7$ respectively. The exponent $j=3^{389}$ works at all three remaining powers of three by Euler's theorem and uniqueness of the involution modulo an odd prime power. Now $d=392$, $L=1580000$, $B=1$ and $r=14$. Use the sharper [grid inequality (1)](separated-grid.md), since $q>\max(L^{14},4dL^2+1)$.

With one or two singleton primes the largest singleton exceeds the product of the others, contradicting [the dominant-singleton test](reflection-bound.md#3-when-a-singleton-dominates-the-other-singletons). With three, $v=q$ and the bound in §3 fails since $\log q<440$ and $q>(256\cdot27\cdot883^{16})^2$. With none, use the square exclusion. Thus the proposed conclusion covers **all** $n=2^c p_1^{a_1}p_2^{a_2}q^{a_3}$ with $c\ge0$ and all $a_i\ge1$.

## 5. Growing supports and growing discarded factors

One may also let $k$ and the discarded factors $b_p$ grow. Retain the simultaneous congruences. Put $C=\prod_{p\mid m} b_p$. For any fixed $0<\eta,\delta<1$ it suffices that
$$
 k\le (1-\eta)\log_2\log m,\qquad
 b_q\log(2C)\le(\log m)^{1-\delta}
$$
for sufficiently large $m$ depending only on $\eta,\delta$. Here $\log_2$ is base two and $\log$ is natural. The second condition treats the largest prime differently because the [shift](separated-grid.md#4-the-long-interval-and-its-two-edges) is chosen to vanish at every other prime.

Indeed $d\le (8k)^k C$ and $r\le8k b_q$. Thus
$$
 k^2r\log L\ll k^3 b_q(k\log(2k)+\log(2C))=o(\log m).
$$
Since $\log q\ge(\log m)/k$, this gives the required grid inequality. Now $\log v\ge(\log m)/(3k)$. Taking logs on the right in the bound for $\sqrt v$ gives at most
$$
 O\big(k+(\log m)^{1-\eta}\log\log m\big)=o((\log m)/k),
$$
a contradiction. This is the full range in $k$ supplied by the inverse-slope estimate, subject to the two displayed restrictions and the common congruences.

This paper proof uses the linked drafts including the Kloosterman estimate in the inverse-slope calculation. The growing-support statement requires the simultaneous congruences at each radical. There is no unrestricted conclusion for arbitrary $p,q$, no end-to-end Lean verification and no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
