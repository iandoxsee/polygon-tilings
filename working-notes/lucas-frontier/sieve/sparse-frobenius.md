# What must survive every short comparison at a late Lucas failure?

**Proof draft for independent review.** Let $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$ for coprime nonzero integers $P,Q$. Assume the roots $\alpha,\beta$ of $X^2-PX+Q$ have ratio $\gamma$ of infinite order. A witness is a prime outside $\Delta=P^2-4Q$ first dividing the sequence at $n$ and occurring there to odd order. A failure means there is no witness.

[Granville, §7](https://arxiv.org/abs/1212.6306) asks for a threshold depending on the sequence beyond which there are no failures. We work in the nondegenerate setting above. We obtain a new **necessary condition** for failure. The threshold remains open.

## Why change the test?

Let $C=|\Phi_n(\alpha,\beta)|$ be the last cyclotomic factor, $n>1$. For $B=C L$ dividing $|U_n|$, write $\operatorname{sf}(B)$ for the product of primes occurring to odd order. Then
$$
 \frac{\operatorname{sf}(B)}{\gcd(\operatorname{sf}(B),nL)}
 = \prod_{\ell\text{ a witness at }n}\ell.
$$
All the [integer filters](escape-filter.md) give **exactly the same answer** after this correction. Every prime of $C$ outside $n$ first occurs here and has its full valuation in $C$, so cannot divide $L$. For Fibonacci at 15, $C=61$ and both 122 and 305 leave 61. The general identity is [checked in Lean](ExactWitness.lean).

Instead keep the individual algebraic factors whose product gives $C$ up to sign. At failure, corrected ratios of these factors give quadratic extensions of a single field. There could be many such extensions for reasons unrelated to the sequence. A way to remove an entire source of them is to compare each square class with its translate by a symmetry fixing that source. Our result says many independent classes must **still** survive. We can choose the symmetry after seeing the field.

![A difference kills an inherited class but leaves a new independent comparison.](sparse-frobenius.svg)

## 1. Statement

Write $\zeta=\exp(2\pi i/n)$, $K=\mathbb Q(\zeta+\zeta^{-1})$, $G=(\mathbb Z/n)^\times/\{\pm1\}$, $H=4(P^2+4|Q|)$. Let $V$ be the binary character space of the ordinary ideal class group of $K$ for real roots, or of its narrow class group for nonreal roots. Equivalently these are the quadratic square classes giving extensions unramified at every finite place, with splitting at all real places also required in the ordinary case. We write the class operation additively. The action of $g\in G$ sends the class of $u$ to that of $\sigma_g u$, where $\sigma_g$ raises roots of unity to power $g$ before restriction to $K$.

**Proposed theorem.** Fix $r\ge1$. For $Q\not\equiv2\bmod4$ and any sufficiently large failure $n$, every set of $r$ distinct $g_i\in G$ satisfies
$$
 \dim_{\mathbb F_2} (\sigma_{g_1}+\cdots+\sigma_{g_r}) V
 \ \gg_r\ \frac{(\log n)^2}{\log H}. \tag{1}
$$
Here $\log n\ge 20000 r^2\log H$ suffices for the coefficient condition, in addition to a threshold depending only on $r$. Logs are natural. There is no restriction on the number, size or exponents of the prime factors of $n$. The $g_i$ may vary with $n$.

* At $r=1$ the [general estimate](class-growth.md) for fixed coefficients was of order $\log n\log\log n$. The [earlier Frobenius proof](frobenius-lift.md) gave $(\log n)^2/\log\log n$ when the largest prime was at least a fixed power of $n$. Now the lower bound is of order $(\log n)^2$ in both settings.
* At $r=2$ **every** nonidentity symmetry must move a space of dimension at least this large, measured by the rank of $1+\sigma_g$. Faithfulness alone gives a lower bound of one.
* If $g_1,\ldots,g_k$ have distinct subset products, apply (1) to $\prod_i(1+\sigma_{g_i})$ with $r=2^k$. It annihilates the sum of the spaces fixed by the selected symmetries individually. The images also split at every finite place whose decomposition group contains any selected symmetry, since evaluation of an unramified character at a fixed prime is invariant under that symmetry. We require fixed $k$ here.

The key step is to compress **arbitrary** multipliers $g_i$ to small exponents simultaneously. An ordinary change of primitive root might fail since the multiplier provided by approximation need not be a unit. We enlarge the field for the calculation and impose one equation on the new variable to keep track of the missing phase.

## 2. Compressing products with a common denominator

Set $\delta=1/(100r)$ and
$$
 B(X)=P^2-2Q-Q(X+X^{-1}),\qquad f(X)=B(X)R(X),
$$
where $R$ is any one of $1,\ \pm(2+X+X^{-1}),\ -1\pm(X+X^{-1})$. The zeros of $R$ have order dividing six. Those of $B$ are $\gamma,\gamma^{-1}$.

**Lemma.** Take a nonempty set $I\subset G$ of size $s$ with $s\log H\le (\delta/100)\log n$. Suppose $1\le d\le\sqrt n$ and for each $u\in I$ there is a signed representative such that
$$
 du=a_u+n b_u,\qquad 0<a_u\le n^{1-14\delta}.
$$
Then for all sufficiently large $n$ in terms of $r$ alone,
$$
 \prod_{u\in I}f(\zeta^u)\quad\text{is not a square in }\mathbb Q(\zeta). \tag{2}
$$

Suppose it equals $y^2$. Then $y$ is integral and the mean of $|\sigma y|^2$ over embeddings is at most $H^s$, by bounding each factor on the unit circle. The [elementary expansion in §2](class-growth.md#2-short-expressions-in-a-cyclotomic-field) expresses $y=Y(\zeta)$ for an **integer** polynomial $Y$ with at most $401!\,H^{4s}\le n^{0.1\delta}$ terms. Though stated there for rational coefficients, the induction gives integers. The base uses the integral power basis, and each recursive step uses integral coefficients or differences of two such coefficients.

Write $\eta=\exp(2\pi i/d)$. Work with Laurent polynomials modulo $Z^n-\eta$. Define
$$
 F(Z)=\prod_{u\in I} f(\eta^{b_u} Z^{a_u}),\quad
 A(X)=\prod_{p\mid n,\ p\ {\rm prime}}(1-X^{n/p}),\quad
 W=A(Z^d)Y(Z^d).
$$
At $Z=\exp(2\pi i/(nd))$ we have $Z^d=\zeta$ and $\eta^{b_u}Z^{a_u}=\zeta^u$. Distinct $u$ give distinct pairs $(a_u,\eta^{b_u})$, by cancellation of $d$ modulo $nd$.

Every root of $Z^n=\eta$ is indexed by an exponent $v=1+dk$ modulo $nd$. If $Z^d$ is primitive of order $n$, then $(v,n)=1$ and hence $(v,nd)=1$. It is a conjugate under an automorphism fixing $\eta$. Thus $Y(Z^d)^2=F(Z)$ there. At every other root $A(Z^d)=0$. The number of primitive choices is
$$
 n\prod_{p\mid n,\ p\nmid d}(1-1/p)\ \ge\ \varphi(n).
$$
This handles common factors of $n,d$. In particular the same identities hold after reduction at a prime of characteristic $\lambda\nmid nd$, as the $nd$th roots remain distinct.

Let $T$ be the support of $W$ reduced modulo $Z^n-\eta$ **before** choosing the reduction prime. Wrapping around the circle multiplies a coefficient by a power of $\eta$. It introduces no extra terms. Both $|T|$ and the number of term pairs in the product defining $W$ are bounded by
$$
 K_0=2^{\omega(n)}n^{0.1\delta}\le n^{0.3\delta}
$$
for large $n$, since the number of distinct prime divisors $\omega(n)=o(\log n)$.

## 3. One prime for spacing and simple zeros

Choose a prime $\lambda\in[L,2L]$ with $L=n^{2\delta}$. We require it to avoid $2ndQ\Delta\prod a_u$, costing $O((\log n)^2)$ candidates. We impose two more requirements.

**Spacing.** Any two integers $e,e'$ at distance at most $n^{1-10\delta}$ whose residues modulo $n$ belong to $\lambda T$ must be congruent modulo $\lambda$. Otherwise write $e-e'=\lambda(t-t')-mn$ for $t,t'\in T$. Then
$$
 \left|\frac{t-t'}{n}-\frac m\lambda\right|\le n^{-10\delta}/L,\qquad\lambda\nmid m .
$$
For each ordered pair there is at most one such prime. Distinct reduced fractions of these denominators are at least $1/(4L^2)$ apart. We lose at most $K_0^2=o(L/\log L)$ primes.

**Simple zero.** Let $v$ be the order of the reduced ratio $\gamma$ over $\mathbb F_{\lambda^2}$. It divides $\lambda-1$ or $\lambda+1$ by the action of Frobenius on the two roots. Discard $v\le n^{\delta/2}$, costing $O(n^\delta\log H)$ primes by counting prime divisors of $\prod_{1\le i\le n^{\delta/2}}|U_i|$. Indeed none of these integers vanish and $\log|U_i|=O(i\log H)$ by the recurrence.

Exclude also $v$ dividing any of
$$
 2d,\qquad 6da,\qquad d(a+a'),\qquad d|a-a'|
$$
where $a$ ranges over slopes and the last two expressions use unequal slopes. Each positive integer here is $O(n^2)$ and has $n^{o(1)}$ divisors by the elementary divisor bound. For each divisor $v>n^{\delta/2}$ there are $O(L/n^{\delta/2}+1)$ integers in the two allowed residue classes. There are $O((\log n)^2)$ expressions. Since $\delta$ is fixed, the total excluded is $o(L/\log L)$. The prime number theorem now supplies $\lambda$.

Take any nonzero $x$ in the algebraic closure solving $\eta^b x^a=\gamma$ for one pair, using reduced coefficients. The corresponding $B$ factor has a simple zero since $\lambda\nmid aQ\Delta$. Any reference zero at slope $a'$ would imply $\gamma^{6da'}=1$. Another $B$ zero at unequal slope would imply $\gamma^{d(a'\pm a)}=1$ by raising both equations to remove $x$ and the phases. At equal slope it requires equal phases or $\gamma^{2d}=1$. All are excluded. Hence $F$ has a simple root away from zero.

## 4. Why a sparse polynomial cannot supply the missing multiplicity

Put $m=(\lambda-1)/2$. In characteristic $\lambda$ we have
$$
 W^\lambda = V_0 F^m\pmod{Z^n-\eta},
 \qquad V_0=A(Z^d)^\lambda Y(Z^d).
$$
This holds on every root by §2 and the modulus is separable. The left side has support contained in $\lambda T$ modulo $n$. The right multiplier $V_0$ has at most $K_0$ terms by Frobenius. It is nonzero in the quotient. Indeed the width (largest exponent minus smallest) of $F$ is at most $4s n^{1-14\delta}<\varphi(n)$, so the nonzero Laurent polynomial $F$ cannot vanish at every primitive choice. Here we used $\varphi(n)=n^{1-o(1)}$.

Write $w$ for the width of $F^m$. We have
$$
 K_0(w+1)\le K_0(1+2\lambda s n^{1-14\delta})< n^{1-10\delta}.
$$
On the exponent circle of length $n$, cut the support of $V_0$ at every gap greater than $w$. Such a gap exists by the inequality. Lift each cluster to consecutive integer coordinates, adjusting coefficients by powers of $\eta$ to preserve the residue in the quotient. The product of a cluster $C_0$ with $F^m$ occupies an interval of length at most $K_0(w+1)$, and the possible intervals for distinct clusters are disjoint modulo $n$. This follows by extending each cluster on the two sides by the extreme exponents of $F^m$. No two terms within a lifted product wrap onto the same residue.

Thus the nonzero **ordinary Laurent product** $C_0 F^m$ has all exponents congruent modulo $\lambda$, by the spacing condition on the left side. It is a monomial times a polynomial in $Z^\lambda$, so its multiplicity at $x$ is divisible by $\lambda$. Since $F$ has a simple zero,
$$
 \operatorname{mult}_x(C_0)\equiv(\lambda+1)/2\pmod\lambda .
$$

For a nonzero Laurent polynomial with $k$ terms at a nonzero point, its multiplicity modulo $\lambda$ is strictly less than $k$. Indeed if the residue is positive, applying $Z\,d/dZ-e$ for any occupied exponent $e$ kills at least one term and lowers the multiplicity by exactly one, by the leading Taylor coefficient. Induct on the number of terms, starting with a monomial. This contradicts $k\le K_0<\lambda/2$, proving (2). The [Lean lemma](SparseMultiplicity.lean) even counts occupied residue classes instead of terms. Shifting a Laurent polynomial by a monomial preserves the multiplicity at $x\ne0$ and translates the exponent residues.

## 5. From a failure to the rank bound

Use the [unramified-class calculation in §1](class-growth.md#1-from-failure-to-unramified-classes), including its treatment at 2. For $4\mid Q$ take $R=1$, for even $P$ take $R=\epsilon(2+X+X^{-1})$, and for odd $PQ$ take $R=-1+\epsilon(X+X^{-1})$, where $\epsilon\in\{\pm1\}$ is congruent to $-Q$ modulo four when needed. For real roots with odd $PQ$ the [previous Lean theorem](../../lean/proof.md) already rules out failures from 13 onward. This avoids any claim of positivity for the last reference.

At failure there is a divisor $h\le\sqrt{2n}$ such that for every unit $j\equiv1\bmod h$,
$$
 [w_j]=[f(\zeta^j)]+[f(\zeta)]\in V .
$$
Indeed replacing $B/R$ by $BR$ preserves square class. When there is no odd exceptional valuation use $h=1$. Otherwise with $q$ the largest prime of $n$ write $n=q^e h$ with $h\le q+1$ as in that calculation. The chosen automorphisms belong to inertia at $q$, and $h^2\le2n$.

Here is where simultaneous approximation enters. Take representatives for $g_i$ and use the $2r$ coordinates $g_i/n,hg_i/n$. Partition the unit cube into $M^{2r}$ boxes of side $1/M$ with $M=\lceil n^{20\delta}\rceil$. Two of the multiples from 0 through $M^{2r}$ agree in box modulo one. Their difference gives $1\le d\le M^{2r}\le\sqrt n$ such that all $dg_i,dhg_i$ have centered residues of magnitude at most $n^{1-20\delta}$ modulo $n$.

For $j=1+t h$, $1\le t\le n^{5\delta}$, retain units modulo $n$. There are at least $n^{5\delta-o(1)}$ by inclusion-exclusion. Each prime of $n$ not dividing $h$ removes one residue class, giving main term at least $\lfloor n^{5\delta}\rfloor\varphi(n)/n$ and error at most $2^{\omega(n)}$. The labels are distinct up to sign since $j<n/2$ for large $n$. The centered residues of $dg_i j$ are nonzero and have magnitude at most $(1+n^{5\delta})n^{1-20\delta}\le n^{1-14\delta}$. Either sign works because $f(X)=f(X^{-1})$.

Greedily choose $N\ge n^{4\delta}$ labels whose blocks $\{g_i j:1\le i\le r\}$ are pairwise disjoint in $G$. Each choice excludes at most $r^2$ labels, by solving $g_i j=g_{i'}j'$ in $G$.

Put $T_0=\sum_i\sigma_{g_i}$ and $t_0=\lfloor\log n/(20000r^2\log H)\rfloor$. Compare sums of $T_0[w_j]$ over two different subsets of $t_0$ chosen labels. The common denominator classes cancel. Equality would give a square on the union of blocks from the nonempty symmetric difference. There are at most $2rt_0$ factors, within (2), a contradiction. Thus
$$
 \dim T_0 V\ge\log_2\binom{N}{t_0}\ge t_0\log_2(N/t_0),
$$
which proves (1). In fact all images counted here come from this particular collection of Lucas classes.

## 6. What a cutoff would require

For fixed coefficients a sufficient condition along any family of indices is that for some **bounded** number of distinct symmetries, chosen separately at each index, the rank of their sum on $V$ is $o((\log n)^2)$. One could even work on the smaller span generated by the available Lucas classes under the failure hypothesis. The bound (1) alone gives no such upper estimate.

**A test on smaller fields.** At a failure the same lower bound in (1) is necessary for the corresponding class rank of **every** subfield $F\subset K$ with $[K:F]=r$ fixed. Indeed take the sum over $\operatorname{Gal}(K/F)$. On ideal classes it is norm to $F$ followed by extension back to $K$, also for narrow classes since both maps respect total positivity. This follows on prime ideals from the ramification and residue degrees. The dual map on binary characters is the same group sum since inversion permutes the subgroup. Its rank is therefore bounded above by the binary class rank at $F$. In particular one sufficiently small rank at a subfield of bounded relative index rules out failure, even if the full rank is large. The argument works also for even $r$, when division by the group order would fail.

**Why the distinction matters.** A universal $o((\log n)^2)$ upper bound for the whole ordinary rank is false. Here is a construction using the classical Chevalley ambiguous class number formula and Linnik's least-prime theorem. For a prime $m>3$ put $F=\mathbb Q(\zeta_m)^+$ of degree $d=(m-1)/2$. Choose primes $s,t\equiv1\bmod 4m$ congruent to 1 and 2 respectively modulo 3. Linnik applied modulo $12m$ gives choices polynomial in $m$. Take $n=mst$. Then $E=F(\sqrt{st})$ lies in $K$ by the quadratic subfields of the prime cyclotomic fields. Both primes split completely in $F$ and give $2d$ ramified primes in $E/F$. The extension is quadratic and totally real.

Write $A$ for the subgroup of the ordinary class group of $E$ fixed by $\operatorname{Gal}(E/F)$. Chevalley's formula gives
$$
 |A|=\frac{|\operatorname{Cl}(F)|\, 2^{t_0-1}}
 {[\mathcal O_F^\times:\mathcal O_F^\times\cap N_{E/F} E^\times]}
 \ge |\operatorname{Cl}(F)|\,2^{d-1},
$$
since the number $t_0$ of ramified places is at least $2d$ and all squared units are norms, so the unit index is at most $2^d$. On $A$ the norm followed by extension of ideals is squaring. Thus the norm kernel there is killed by 2 and has dimension at least $d-1$. Consequently the binary character space at $E$ also has dimension at least $d-1$. Passing to $K$ by extension of the quadratic fields loses at most three dimensions, since $\operatorname{Gal}(K/E)$ is a subgroup of an abelian group generated by three elements. Base change preserves unramifiedness and splitting at real places.

This produces at least $d-4$ dimensions while $\log n=O(\log m)$. But **all these particular characters** are killed by $1+\sigma_g$ for any nonidentity $g\in\operatorname{Gal}(K/E)$. This subgroup is nontrivial for large $m$. There is no reason yet why other characters should be few. The construction concerns class groups, and supplies no Lucas failure.

**Other coefficient cases.** For real roots and $Q\equiv2\bmod4$, Granville's Theorem 3 gives the cutoff 7 with $b=P,c=-Q$. For nonreal roots with $Q\equiv2\bmod4$, if $p^2\mid n$ for a prime $p$, use [sampling](class-growth.md#6-repeated-primes-in-the-remaining-complex-family) with coefficients $\alpha^p+\beta^p,Q^p$ at $m=n/p$. Failure passes down, and $H'\le H^{2p}$. Thus for large $m$ and $40000 r^2 p\log H\le\log m$, every such sum at $K_m$ has narrow character image of dimension $\gg_r(\log m)^2/(p\log H)$. This gives no direct statement of (1) for squarefree indices in this last coefficient case. For stronger estimates on **total** narrow rank for fixed nonreal recurrences see the [separate signature argument](stride-window.md).

## Verification and sources

Run `python3 -B audit_sparse_frobenius.py` here. The [finite checks](audit_sparse_frobenius.py) cover 623 choices of $(n,d)$, 218 with common factors, 642,791 phase evaluations in prime fields, 4,353 cluster tests and 2,376 integer filters. They check the algebra and examples, not the asymptotic estimates.

Run `bash working-notes/lucas-frontier/sieve/verify_sparse.sh` from the repository root with the [Lean project](../../lean/README.md) available. See the [integer test log](exact-witness-lean.txt) and [polynomial log](sparse-multiplicity-lean.txt). The class-field input, simultaneous approximation, prime choice, cluster decomposition and rank count remain paper proofs.

For the standard results used above see the references in [class growth](class-growth.md), Franz Lemmermeyer, *The Ambiguous Class Number Formula Revisited*, and Yu. V. Linnik, *On the least prime in an arithmetic progression*, I and II (1944). We make no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, audits and formalization.
