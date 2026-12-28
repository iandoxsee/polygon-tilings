# Isolating the extra sign in Stanley's polynomial

**Research draft for independent review.** This note gives a rate for the rarity of one source of reducibility and a reduction of the remaining branch test. The rate needs no density theorem for Pell factors. We use the [Galois description of labels](label-orbits.md) and the classical Fermat right triangle theorem. Ian Doxsee used Astra extensively.

For a width $k$ put $n=k+1$. The rectangle product makes a choice between two branches at each position. Even $n$ adds an overall sign. Call $n$ a **sign split** if the branch choices form one Galois orbit but the complete labels form more than one. Such an $n$ is even. There are exactly two orbits in this case, since each projects onto all branch choices and each fiber has size two. They contain the all-positive product with its two overall signs separately, so uniqueness at maximum magnitude gives two distinct irreducible factors of equal degree.

~~~text
Are the ordinary branch choices one orbit?
       no  →  reducible already
       yes →  n odd  →  irreducible
              n even →  can the overall sign change independently?
                          yes → irreducible
                          no  → two factors of equal degree
~~~

## 1. A bound valid at all scales

**Proposed theorem.** Let $S(X)$ count sign splits with $2\le n\le X$. For every $0<c<1$,

$$
S(X)\ll_c X\exp\!\left(-c\sqrt{\log X\log\log X}\right).
$$

For the subcount with every block good, the same holds for every $0<c<\sqrt2$. Good means $L_m$ has an odd prime outside $m$ to odd valuation. The conclusion does not bound failures of branch transitivity. In particular it does not give this rate for convergence of the **full** irreducibility density.

### A restriction at the largest prime

Write $p$ for the largest prime factor of $n$ and, for odd $p$, let $h_p$ be the order of $\rho=(1+\sqrt2)/(1-\sqrt2)$ over $\mathbb F_{p^2}$. It is independent of the choice of square root and divides $p-1$ or $p+1$. Also $p\mid P_j$ for the Pell sequence exactly when $h_p\mid j$. The order is greater than two since the characteristic roots have nonzero sum and difference modulo $p$.

**Claim.** Every sign split with odd largest prime $p$ satisfies $p^2\mid n$ or $p h_p\mid n$.

Suppose to the contrary that $n=ap$, $p\nmid a$ and $h_p\nmid a$. All branch blocks with orders dividing $a$ are transitive together by projection. Their cyclotomic fields and attached radicals are unramified at $p$. Indeed $p$ divides neither the conductors nor any $L_m$ for $m\mid a$, since $L_m\mid P_m$. Thus adjoining $\sqrt{n/2}$ allows the extra sign to change independently, by its odd valuation at $p$.

Each block $m\mid n$ involving $p$ must be good. To see this, recall that for an odd prime $q\mid m$, reduction of the homogeneous cyclotomic factor gives $q\mid L_m$ only when $m/q^{v_q(m)}=h_q$. This follows by reducing $\Phi_m$ to $\Phi_{m/q^{v_q(m)}}^{\varphi(q^{v_q(m)})}$ and using separability at the remaining order. Therefore $q$ is the largest prime of $m$ and here would have to be $p$, which is excluded by $h_p\nmid a$. Since $L_m$ is odd, failure of goodness forces $L_m$ square.

For $m$ involving $p$, the only case where $\Phi_m(-1)$ can differ from 1 is $m=2p$ since $p$ occurs once. For all the other blocks a square $L_m$ makes the block parity invariant, contradicting branch transitivity. The case $2p$ is settled just below. Thus all these blocks are good. Append them in increasing order of $\operatorname{lcm}(2,m)$ as in the [block lemma](stanley-density.md#2-adding-a-block). A witness prime $\ell$ is at least $2p-1$, so misses all conductors and the extra quadratic field's discriminant. It detects one new position to odd valuation and no earlier one by uniqueness of the order $h_\ell$. This permits independent flips of each new branch, contradicting a sign split.

**The case $2p$.** For odd prime $p$, $L_{2p}=P_{2p}/(2P_p)=X_p$ with $X_p=((1+\sqrt2)^p+(1-\sqrt2)^p)/2$. If $X_p=x^2$ then $x^4+1=2y^2$ with $y=P_p$ and $x>1$. Here is a short reduction to Fermat's theorem that a rational right triangle cannot have positive square area. Set $u=2x^2$, $v=4xy$, so $v^2=u^3+4u$. Put $w=u+4/u$ and $z=v(1-4/u^2)$. Direct multiplication gives $z^2=w(w^2-16)$ and $w>4,z>0$. The numbers

$$
(w^2-16)/z,\quad 8w/z,\quad (w^2+16)/z
$$

form a rational right triangle of area 4, impossible. This argument for the classical nonsquareness input also avoids needing any classification of larger composite indices.

### Counting possible largest primes

For $Y\ge3$ we have

$$
\sum_{Y<p\le 2Y}\frac1{p h_p}\ll Y^{-1/2}.
$$

Indeed primes with $h_p\le H$ divide $\prod_{j\le H}P_j$, whose logarithm is $O(H^2)$. In a dyadic range $H/2<h_p\le H$ this gives a cost $O(H/Y)$. Sum through $\sqrt Y$ and bound the larger ranks trivially.

For the good-block subcount this improves to $O(\log Y/Y)$ when $p$ occurs once. By the [norm criterion](irreducibility.md) the target $n/2$ is a product of block classes. No selected order can involve $p$, since its odd outside witness would exceed $p$ and must divide $n$ by the [outside kernel argument](sign-classification.md#2-why-the-search-becomes-small). Thus $p$ must occur in the outside kernel of the selected order $h_p$. It is the largest prime of that kernel, so at most one such $p$ is possible for each $h_p\le2Y+1$. Summing $1/(Yh)$ proves the improvement. The repeated-prime cost $\sum_{Y<p\le 2Y}p^{-2}$ is $O(1/Y)$ in either case.

### Combining with smooth numbers

Write $L=\log X$, $T=\sqrt{L\log L}$ and let $\Psi(V,y)$ count positive integers at most $V$ whose prime factors are at most $y$. For each dyadic range $Y<p\le2Y$ the preceding divisibilities bound the count by a sum of $\Psi(X/d,2Y)$ for $d=p^2$ or $p h_p$. Use $a=1/2$ in general and $a=1$ for good blocks. The sum of $1/d$ per range is $O((1+\log Y)Y^{-a})$.

For $T/4\le\log Y\le4T$ choose $\sigma=1-(1/2-\epsilon)\log L/\log(2Y)$ with $0<\epsilon<1/2$ fixed. Rankin's inequality gives

$$
\Psi(V,2Y)\le V^\sigma\prod_{\ell\le2Y,\ \ell\ {\rm prime}}(1-\ell^{-\sigma})^{-1}.
$$

The log of the Euler product is $O(L^{1/2-\epsilon}\log\log(2Y))=o(T)$, by $\ell^{1-\sigma}\le L^{1/2-\epsilon}$, Mertens' bound and $\sigma\to1$. Also $\log d\le2\log(2Y+1)$, so $d^{1-\sigma}=\exp(o(T))$. The cost of this range is at most

$$
X\exp\left(-a\log Y-\frac{(1/2-\epsilon)L\log L}{\log(2Y)}+o(T)\right)
\le X\exp\left(-(2\sqrt{a(1/2-\epsilon)}+o(1))T\right).
$$

All smaller ranges together fit in $\Psi(X,2\exp(T/4))$ with exponent saving $(2-4\epsilon+o(1))T$. This includes powers of two. For larger ranges sum $X/d$ directly, saving $(4a+o(1))T$. There are $O(L)$ ranges. Taking $\epsilon$ sufficiently small proves the theorem.

## 2. Reducing the remaining arithmetic test

Here is an exact reduction for any given list of blocks, useful when the norm criterion misses some orders. It works with or without the overall sign. For $m>2$ let $U_m$ denote the set of odd primes dividing $L_m$ outside $m$ to odd order. Start by keeping every block with $U_m$ empty. If testing the extra sign also keep that coordinate. Form a set of active odd primes from the retained orders and the prime divisors of $\operatorname{sf}(n/2)$ if using the extra sign.

* Whenever a remaining block has **all** its witnesses in the active set, keep that block too and add the odd prime divisors of its order.
* Repeat until nothing changes. Test transitivity on just the retained blocks and the extra sign if requested, using the [subset criterion](label-orbits.md#2-an-exact-subset-test) with the corresponding positions.

**Justification.** Append the discarded blocks in increasing score $\operatorname{lcm}(2,m)$. For each discarded block some witness $\ell$ lies outside the final active set. It misses the retained orders and is unramified in the extra quadratic field. It also misses the earlier discarded orders by the score inequality $2\ell>\operatorname{lcm}(2,m)$. The proof of the block lemma therefore applies, preserving transitivity in both directions. Use the cyclotomic compositum of only the orders so far, adjoining the extra square root separately. Prematurely adjoining all roots of unity of order $2n$ could ramify a witness. After restriction, any needed automorphism extends to the larger normal extension.

There is a way to find all candidate additions **given the initial exceptional list**. For each active prime $\ell$ the only possible order with $\ell\in U_m$ is $m=h_\ell$. All odd prime divisors of this order are smaller than $\ell$, since $h_\ell\mid\ell\pm1$. Thus the candidates from a finite starting set lie in a finite descending list independent of any upper bound on the width. The active set rule above may retain fewer orders than that list.

For a branch-only test with no exceptional blocks nothing remains. More generally, for any fixed finite set of exceptional orders one can test all interactions with good blocks by taking the descending list, testing only subsets compatible with the divisor conditions. Finding all exceptional orders for unrestricted parameters is still open.

## 3. What this gives for density

The sign-split estimate shows directly that the branch-only test and full irreducibility agree outside a set of density zero. It isolates the part of the [density argument](stanley-density.md) which requires no large-divisor tail estimate. That separate estimate is still used to establish existence and positivity of the limiting density in the draft.

An ordinary square $L_m$ with $\Phi_m(-1)=1$ and $7\nmid m$, $30\nmid m$ would force a strict drop below $29/35$ by invariance of its block parity on every multiple. In contrast a hypothetical $qL_m$ square for $q\mid m$ need not give that same parity obstruction. The reduction above specifies which other orders could participate. The finite classification through $2^{32}-1$ leaves this question open at larger indices.
