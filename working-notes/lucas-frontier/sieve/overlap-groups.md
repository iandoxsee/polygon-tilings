# Counting pairs of overlapping endpoints

**Proof draft.** A long list of endpoints may collide modulo the largest index prime. We can still force an isolated endpoint by retaining a suitable quotient at each smaller prime. The key is to count **pairs of different displacements**. A single displacement may have small denominator and so occur frequently. Two distinct ones fitting the same short interval must have a large least common denominator.

Take the [quadratic extension setting](sign-extension.md). Thus $P,Q$ are nonzero coprime integers with $Q\equiv2\bmod4$ and $\Delta=P^2-4Q<0$. For $U_0=0,U_1=1,U_{i+2}=P U_{i+1}-Q U_i$ a witness is a prime outside $\Delta$ first dividing the sequence at the specified index and occurring there to odd order. Take $n=N$ or $2N$ with $N$ odd nonsquarefree and having at least two distinct prime factors. Write $m=\operatorname{rad}N=Mq$ with $q$ the largest prime, and $e$ the odd part of $q-1$.

For each prime $p\mid M$ choose an odd divisor $d_p\mid p-1$ so that a **common** power of two is $-1$ modulo $e$ and every $d_p$. We can always take $d_p=1$ if $e$ satisfies the condition. Put
$$
 b_p=(p-1)/d_p,\qquad c_p=(b_p-1)p/(p-1),\qquad
 D=\prod_{p\mid M}(1+2c_p+c_p^2/p).
$$

**Claim.** If $q>128D$ and a witness is missing, the [sign cutoff](compression.md) satisfies
$$
 k\equiv 0,-1,(m-1)/2\pmod m.
$$
There is no comparison of $q$ with $M$. Each local factor in $D$ is at most $3b_p$ since $b_p-c_p=(p-b_p)/(p-1)\ge1/(p-1)$ and $b_p(p-b_p)\ge p-1$. Hence, for example, with bounded $b_p$ and a fixed number of primes the threshold is uniform in their sizes.

For **three distinct primes** satisfying the hypotheses there is a witness at both $N$ and $2N$ for every choice of positive exponents. Indeed the [quadratic extension](sign-extension.md) excludes returns and the [squareful argument](squareful.md) settles all repeated primes. With two singleton primes their larger member dominates the other, so [reflection, §3](reflection-bound.md#3-when-a-singleton-dominates-the-other-singletons) applies if it is at least seven. With one singleton this test still applies. If all singleton primes are at most five then $q$ repeats and $\varphi(H)\ge q-1>15$ exceeds their product, contradicting §2 there. Here $H$ is the product of the repeated primes. Use the [squarefree result](squarefree-complete.md) if none repeats. For larger supports the cutoff remains an intermediate conclusion, with further exclusions in [the translated polynomial test](translated-polynomial.md).

![Orbit sizes for three primes all congruent to one modulo four.](overlap-groups.svg)

For example take $N=1229^a1997^b1000589^c$ with $a,b,c\ge1$. Here $M=2454313>q$. The three primes are $4\ell+1$ for primes $\ell=307,499,250147$, each $3\bmod8$. Euler's criterion gives $2^{(\ell-1)/2}=-1\bmod\ell$. The exponents are odd so their product works simultaneously. Take $d_p=(p-1)/4$, giving $D<50$. All three index primes are $1\bmod4$.

## 1. A separate parity on each orbit

Let $B_p$ be the subgroup of order $b_p$ in $\mathbb F_p^\times$. Write $U=(\mathbb Z/M)^\times$, $B=\prod b_p$, and let $\mathcal O$ run over the cosets of $\prod B_p$ in $U$. Every coset is stable under negation. Put $K=\min(k\bmod m,m-1-(k\bmod m))$ and let $|\,\cdot\,|_m$ denote least absolute residue in magnitude. We need
$$
 \sum_{d\in\mathcal O}[|Mx+qd|_m\le K]=0\pmod2 \qquad(x\bmod q).\tag{1}
$$

By the [quadratic extension, §§2–3](sign-extension.md), the full sum over $U$ vanishes and the exceptional valuation at $q$ is even. Thus the conjugate quotient $\sigma_a Z/Z$ of that proof has even valuations for **every** unit $a\bmod m$. The only use of $a\equiv1\bmod M$ there was to fix a possible exceptional place. The dyadic argument is unchanged. Its binary sign vector therefore has zero autocorrelation.

Project by summation onto
$$
 \Big(\prod_{p\mid M}\mathbb F_p^\times/B_p\Big)\times \mathbb F_q^\times.
$$
This preserves zero autocorrelation. Evaluate at a character of the first, odd-order factor in $\overline{\mathbb F}_2$ and use a cyclic variable $T$ at $q$. Write $q-1=2^u e$. At each $e$th root of unity, the polynomial and its reciprocal with inverted character have equal multiplicity, truncated at $2^u$. Indeed inversion of both the character and root is the same Frobenius power, and $T\mapsto T^{-1}$ preserves local multiplicities. Their product vanishes modulo $(T^e-1)^{2^u}$. Hence the polynomial vanishes modulo $(T^e-1)^{2^{u-1}}$. Characters separate the odd group algebra, so the sign vector pushes to zero on further quotienting by the sign at $q$.

This last projection groups opposite embeddings together because $-1\in B_p$ for each $p$. By the norm identity of [§1 there](sign-extension.md#1-the-larger-real-field), one obtains the change under $a$ of the prefix sum in (1). Indeed opposite embeddings give the sign of the norm in the real cyclotomic field, and each pair contributes once when $x\ne0$ is fixed rather than $-x$. The prefix folds as in [the sign-fiber calculation](sign-fibers.md#1-projecting-a-self-pairing). Any constant cancels. Since $a$ acts transitively on cosets and nonzero $x$ up to sign, the sum is constant. It is zero because there are an odd number of cosets and the full sum vanishes. At $x=0$ pair $d$ and $-d$.

## 2. Count different displacements together

For each $d\in U$ the two jumps in the summand of (1), counted with multiplicity, occur at
$$
 a_d=\lfloor(K-qd)/M\rfloor,\qquad b_d=\lfloor(-K-1-qd)/M\rfloor\bmod q.
$$
Thus $a_d$ must match an endpoint belonging to some $d-t$ in its own coset. A match with another $a$ requires $0<|t|_M<M/q$. A match with a $b$ requires
$$
 |2K+1-qt|_m<M. \tag{2}
$$
These are necessary conditions by [the endpoint formulas](sign-fibers.md#2-two-lists-of-endpoints). Suppose zero is **not** allowed by (2).

Choose $d$ uniformly in $U$. For a shift $t\bmod M$ put $R=M/\gcd(t,M)$, the reduced denominator of $t/M$. Its probability of preserving the coset at $d$ is
$$
 w_R=\prod_{p\mid R}(b_p-1)/(p-1).
$$
Indeed at each active prime, $(1-u)d=t$ allows exactly $b_p-1$ distinct values as $u$ ranges over $B_p$ except 1. Define $C=\sum_{R\mid M}R w_R=\prod(1+c_p)\le D$.

There is at most one shift satisfying (2) with $w_R>1/2$. Such a shift can use only primes with $d_p=1$, since any retained odd quotient has size at least three. All these fractions have denominators dividing the product of those primes. This product is at most $D$ by $1+2c_p\ge p$ when $b_p=p-1$. Their spacing is therefore at least $1/D$, whereas (2) gives a circular interval of length $2/q$. If that shift exists, fix $d\equiv t\bmod p$ at any prime in its denominator, ruling it out. Leave all other coordinates uniform. Each shift now has probability at most $2w_R$ since the changed local probability was either one or $(p-2)/(p-1)\ge1/2$. Every remaining shift in (2) uses a retained prime, hence has probability at most $1/3$. Without conditioning all shifts in (2) already have probability at most $1/2$.

The chance of any match with another $a$ is at most $4C/q$, by counting at most $2R/q$ nonzero shifts of denominator $R$ in its range. Whenever no such match occurs, choose one matching $b$ deterministically. The chance of making a choice is $s\ge1-4C/q$. For two independent draws the probability of making **different** choices, both defined, is at least $s(s-1/2)>1/4$, since each individual choice has probability at most $1/2$.

For denominators $R,T\mid M$ put $L=\operatorname{lcm}(R,T)$ and $g=\gcd(R,T)$. Two different fractions in (2) have a nonzero difference of magnitude less than $2/q$ modulo one, a multiple of $1/L$. There are at most $4L/q$ such differences. For any fixed difference the first fraction lies in a translate of the grid of mesh $1/g$, giving at most $1+2g/q$ choices. Thus the probability above is at most
$$
 \sum_{R,T\mid M}4w_Rw_T\frac{4L}q(1+2g/q)
 =\frac{16D}q+\frac{32 C^2}{q^2}<\frac14.
$$
Here $Lg=RT$ and $\sum w_Rw_T L=D$ by the four possibilities at each prime. This contradiction proves that zero is allowed in (2).

## 3. The remaining short interval

If $0<K<(m-1)/2$, zero in (2) gives either $L=K<M$ or $L=m-2K-2<M$, with $L\ge1$ in the appropriate case. In the first case take the signed integers $|j|\le L$ prime to $m$. In the second take the complement of the prefix on units and double modulo $m$, giving the signed **odd** integers in the same range prime to $m$. This preserves (1) since every coset has even size and multiplication by two permutes cosets.

Every selected $j$ needs a distinct selected $j'=j-tq$ with $|t|\le2L/q$ and $j'/j\in B_p$ at all $p\mid M$. Thus $L\ge q/2$ by $j=1$. For each $R=M/\gcd(M,t)$ there are at most $4LR/(Mq)$ nonzero $t$ since $M/R$ divides $t$. Each permits at most $A_R=\prod_{p\mid R}(b_p-1)$ residue classes of $j\bmod R$. This bounds the number of positive selected $j$ by
$$
 \sum_{R\mid M}\frac{4LR}{Mq}A_R(L/R+1)\le 8LB/q.
$$
But inclusion-exclusion gives at least $L\varphi(2m)/(2m)-2^{r+2}$ such positions with $r=\omega(M)$. This exceeds the bound since $\varphi(2m)/(2m)\ge\varphi(M)/(3M)$, $2^r\le B$, $L\ge q/2$ and $q>128D\ge128BM/\varphi(M)$. The last product inequality follows from $1+2c_p\ge b_p p/(p-1)$. This excludes every nontrivial $K$ and proves the claim.

[Sample checks](audit_overlap_groups.py) verify the counts independently in small groups. The argument depends on the linked proof drafts and has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
