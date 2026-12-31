# A test for a whole family of return indices

**Proof draft for independent review.** Take any fixed nonempty finite list of Lucas sequences. In each,
$$
 U_0=0,\quad U_1=1,\quad U_{n+2}=PU_{n+1}-QU_n,\quad \Delta=P^2-4Q .
$$
The nonzero integers $P,Q$ are coprime and the roots of $X^2-PX+Q$ have nontorsion ratio $\gamma=\alpha/\beta$. Either sign of $\Delta$ is allowed, and the list may mix them. A **witness** at $n$ first divides the sequence there, avoids $\Delta$ and occurs to odd order. Write $H_i(q)$ for the first positive index where the odd prime $q$ divides a term of sequence $i$. Omit primes dividing any $Q_i\Delta_i$.

**The result.** Set $D=2107=7^2\cdot43$. Among primes $q$ such that $D\mid H_i(q)$ for every sequence, a subset of relative natural density
$$
 1-\frac{442}{2^{21}}=99.9789\ldots\%
$$
has the following property. **Every sequence has a witness at every index $H_i(q)q^a$, $a\ge1$.** For $a\ge2$ alone we can take relative density $1-2^{-21}$. If no $Q_i$ is two modulo four, the latter bound holds for every $a\ge1$. The conditioning set itself has positive natural density among primes. The percentages are for explicit sufficient tests. Actual success may be higher. The tests use only $q$ once the divisibility is known.

![One prime controls all powers at its first rank in each sequence](rank-independence.svg)

In the picture, all the work is done modulo 8429. The first rank is $8428=4D$, so a failure at any exponent would force the zero vector. The four residue readings computed by the [example script](audit_rank_independence.py) are $(1,25,11,8)$ in the polynomial coordinates of the [certificate](one-sided-dyadic.md). They rule out that possibility. The script also checks $q=12641$ at $(P,Q)=(3,5)$ with $H=6321$. The example calculations do not construct the new primes.

Why test these indices? The old prime $q$ occurs once in the cyclotomic factor at each of them. That one odd valuation can hide the absence of a new prime. In the [real-root argument](return-rank.md) a different method already excludes that possibility without the condition on $H$. The interest here is a common argument including complex roots. We do **not** settle [Granville's question, §7](https://arxiv.org/abs/1212.6306), which asks for a witness at every sufficiently large index for each fixed sequence. Most indices are outside this return family.

## 1. A pointwise obstruction

Write $K_f=\mathbb Q(\zeta_f)^+$ for odd $f>1$, $\eta_{f,j}=\zeta_f^j+\zeta_f^{-j}$ with compatible roots. In $K_D$ use any Galois-stable space $V$ of totally positive units modulo squares, of binary dimension $d$. Let $E=K_D(\sqrt{V})$. By Kummer theory its relative Galois group is $V^*$, the binary dual, and $E/\mathbb Q$ is Galois. At a split prime of $K_D$ above $q$, Frobenius is the functional recording which units are nonsquares modulo that prime. Changing the prime above $q$ moves the functional around one Galois orbit.

For a unit $w$ divide by a unit square locally at two so it becomes $1+2\beta(w)$ modulo four. The digit modulo two is well defined and additive on square classes, since the residue fields are perfect of characteristic two and squares of units congruent to one modulo two are one modulo four. Define
$$
 T(w)=\operatorname{Tr}_{K_D/\mathbb Q}(\eta_{D,1}\beta(w))\pmod2
$$
using the sum over the dyadic completions. Write $\mathcal O$ for the orbit of $T$. This construction works also for any odd $D>3$ below.

**Claim.** Take even a single sequence, with varying coefficients allowed. Suppose $D\mid H=H(q)$. Then $q$ splits completely in $K_D$, since $H$ is the order of the reduced ratio and divides $q-1$ or $q+1$. At a failure at $n=Hq^a$, put $N=\operatorname{oddpart}(n)$. The Frobenius functional must be

* in $\mathcal O$ if $Q\equiv2\bmod4$, $4\nmid H$, and $N/D$ is squarefree and coprime to $D$,
* zero otherwise.

The first alternative requires $a=1$. For $D=2107$ the [four characters](one-sided-dyadic.md#one-label-for-several-characters) give $d=21$ and $|\mathcal O|=441$ with $0\notin\mathcal O$. So at most 442 functionals can permit **any** failure, with no factor for the length of the list or the number of exponents.

**Proof.** Sample by $t=2^{\max(0,v_2(H)-1)}$ using $P'=\alpha^t+\beta^t$, $Q'=Q^t$. The tested index becomes $n'=n/t=N$ or $2N$. The sampled coefficients remain coprime by reduction at primes dividing $Q$. The sampled rank at $q$ is $H/t$. A witness there would lift to one in the original sequence. Indeed its original rank $r$ satisfies $r/\gcd(r,t)=n'$, forcing $r=tn'$ as $t=1$ or $n'$ is even. The sampled discriminant is $\Delta U_t^2$ and $U_{tn'}=U_t U'_{n'}$, so the exclusions and valuation lift too.

Put $s=1$ at $N$, $s=-1$ at $2N$ and $B=P'^2-2Q'-sQ'\eta_{N,1}$. Its norm is the cyclotomic factor at $n'$. The [order and lifting calculation](return-rank.md#1-locate-the-old-factor) uses only the reduced order and unramifiedness at $q$ for this step. In detail, $q$ divides this factor exactly once, since powering $\gamma^{t(n'/q)}$ by $q$ raises the valuation of its difference from one by exactly one, and only the factor at $n'$ in $U'_{n'}/U'_{n'/q}$ can contain $q$. A smaller odd index prime cannot occur because its reduced order would be divisible by $q$ and divide that smaller prime plus or minus one. Two cannot occur since $N>3$. Away from the index, norm divisors have full order, hence even valuation by failure. The linear equation for $\eta_{N,1}$ singles out a unique degree-one prime over any norm divisor since the trace generates the integer ring and $Q'$ is invertible there. Thus the only odd valuation of $B$ is at one prime over $q$.

When $Q'\equiv2\bmod4$ put $A=B$, so $A\equiv1+2\eta_{N,1}\bmod4$. Otherwise use $A=B/R$ with the [reference](common-failure.md#1-pair-the-hypothetical-failures-at-two)
$$
 R=\begin{cases}
 1 &4\mid Q',\\
 \epsilon(2+s\eta_{N,1})&P'\text{ even},\\
 -1+\epsilon s\eta_{N,1}&P'Q'\text{ odd},
 \end{cases}
 \qquad \epsilon=\pm1,\quad\epsilon\equiv-Q'\pmod4\quad(Q'\text{ odd}).
$$
Then $A\equiv1\bmod4$. Here the reference is a global unit. Both $N$ and $N/\gcd(N,3)$ have at least two distinct primes including $q$, so the factors $1-\zeta_N^j$ for $j=1,2,3,6$ are units by the cyclotomic value at one. Factoring $2\pm\eta$ and $1\pm\eta$ gives the assertion.

Pair $A$ with $w\in V$ by quadratic Hilbert reciprocity over $K_N$. All real bits vanish by total positivity. At odd places only the one residue bit above $q$ remains. At two the [unramified symbol formula](one-unit.md#2-the-forced-zero) yields zero or the trace of $\eta_{N,1}\beta(w)$ according to the digit of $A$. If $N=Dm$ with $(m,D)=1$ the relative trace of $\eta_{N,1}$ is $\mu(m)\eta_{D,m^{-1}}$ by the Chinese remainder theorem. If $(m,D)>1$, trace first down by a prime dividing both. The conjugates sum to zero by a geometric progression. This proves the claim since $Q'\equiv2\bmod4$ exactly when $t=1$ and $Q\equiv2\bmod4$.

## 2. Why selecting actual first ranks preserves the proportions

Here is the more general independence statement. Let $G=\operatorname{Gal}(K_D/\mathbb Q)$ and suppose the differences $gv-v$ for $g$ of odd order span $V^*$ as $v$ varies over $V^*$. This holds for the four summands above, since on each a nonidentity character scalar minus one is invertible. Consider any positive-density selection of primes splitting in $K_D$ defined by congruences and finitely many tests on $v_\ell(H_i(q))$ at any fixed primes $\ell$, including two. For any $G$-stable subset $C\subset V^*$ the relative proportion with Frobenius in $C$ is exactly $|C|/2^d$. We may also test whether $H_i(q)/D$ is squarefree when integral.

**Field intersection.** Let $A$ be any finite abelian extension of the rationals containing $K_D$, all root fields and the $m$th roots of unity. Put
$$
 F=A(\gamma_i^{1/m}:\text{all }i).
$$
It is Galois since conjugation fixes or inverts each $\gamma_i$. We claim $E\cap F=K_D$. First $E\cap A=K_D$ because the commutators in $\operatorname{Gal}(E/\mathbb Q)$ generate the full relative kernel by the spanning assumption. Thus $\operatorname{Gal}(EA/A)=V^*$. The group $\operatorname{Gal}(F/A)$ embeds in a product of copies of $\mu_m$ by the multipliers on the chosen roots. Conjugation acts on coordinate $i$ by the cyclotomic exponent times the sign describing the action on $\gamma_i$. Thus the odd-order subgroup of $\operatorname{Gal}(A/\mathbb Q)$ acts trivially on its 2-primary part, since the unit group modulo a power of two has 2-power order. In contrast that subgroup surjects onto the odd-order subgroup of $G$, so $V^*$ has no nonzero quotient on which it acts trivially. The common quotient over $A$ must vanish. This proves the claim, even for even $m$.

**Detecting the ranks.** For each tested prime $\ell$ temporarily require $v=v_\ell(q^2-1)<B$. This bound and the value of $v$ are read by congruences. In the cyclic group $\mathbb F_{q^2}^\times$, for $1\le e\le v$,
$$
 v_\ell(H_i(q))<e\quad\Longleftrightarrow\quad
 \gamma_i\text{ is an }\ell^{v-e+1}\text{th power}.
$$
Take $m$ divisible by all the $\ell^B$. The right side says the square of rational Frobenius fixes a root of $X^{\ell^{v-e+1}}-\gamma_i$, equivalently all its roots, since the relevant roots of unity are fixed. This follows by reduction away from the finitely many bad primes, and is unchanged by inversion of $\gamma_i$. Values $e>v$ are automatic. All the selection tests now depend only on the restriction to $F$.

By the intersection claim each allowed Frobenius element on $F$ fixing $K_D$ has exactly $2^d$ lifts to $EF$, one for each element of $V^*$. Chebotarev counts the conjugacy-stable sets in these proportions. Removing the bound costs density tending to zero, by Dirichlet's theorem since $q^2\equiv1\bmod\ell^B$ allows at most four reduced classes. This also proves existence of the densities before taking a ratio.

To test squarefreeness also truncate the primes at $Y$ beyond all divisors of $D$. An omitted square would require $\ell^2\mid q\pm1$ with $\ell>Y$. Up to $q\le X$, Brun–Titchmarsh for $\ell\le X^{1/4}$ bounds the count by $O((X/\log X)\sum_{\ell>Y}1/\varphi(\ell^2))$. For larger $\ell$ the elementary bound summed through $\sqrt{X+1}$ is $O(X^{3/4}+\sqrt X)$. The upper relative cost tends to zero. This proves the extension, including the choice between the two alternatives of §1 since $H/D$ is squarefree exactly when $4\nmid H$ and its odd part is squarefree. No distribution claim for arbitrary conditions on a moving rank follows.

For one sequence and $a=1$ this gives a small sharpening. Condition on $D\mid H$ and separately on which alternative of §1 applies. The respective fractions passing the necessary test are $441/2^{21}$ and $1/2^{21}$ on any stratum of positive density. In particular the proportion certified for this single exponent is at least $1-441/2^{21}$. The extra one in the simultaneous theorem allows a failure at a different exponent or in a different sequence.

## 3. Why the conditioning set is nonempty and has positive density

We prove this for every fixed $D>1$ whose prime divisors are at least five. For large $B$ take $A$ generated by all root fields and roots of unity of order $\prod_{\ell\mid D}\ell^B$. This is abelian over the rationals. We can include any further fixed abelian field. In each root field $k_i$ the power divisibility of $\gamma_i$ is bounded: there is a finite largest $c_{i,\ell}$ for which it is an $\ell^{c_{i,\ell}}$th power. Indeed any such root is an $S$-unit for a fixed finite set of places, and the $S$-unit group is finitely generated with $\gamma_i$ nontorsion.

**Descent.** If $b^m=\gamma_i$ in $A$ for $m=\ell^j$, $1\le j\le B$, then a root already exists in $k_i$. Some $\sigma\in\operatorname{Gal}(A/k_i)$ acts on $\mu_m$ by an exponent $a\not\equiv1\bmod\ell$, since $[k_i:\mathbb Q]\le2<\ell-1$. Multiply $b$ by a root of unity in $\mu_m$ to arrange $\sigma b=b$, possible since $a-1$ is invertible modulo $m$. For any $\tau$ over $k_i$, commutation now makes $\tau b/b\in\mu_m$ fixed by $\sigma$, hence trivial. This is the [Lean-checked step](KummerDescent.lean), with existence of $\sigma$ supplied here.

Restrict to primes splitting completely in $A$. Write $e=v_\ell(D)$ and $j=B-e+1$. If $\ell^e\nmid H_i(q)$, the reduced ratio must be an $\ell^j$th power in $\mathbb F_q^\times$, since $\ell^B\mid q-1$. This requires complete splitting in $A(\gamma_i^{1/\ell^j})$. The degree over $A$ is at least $\ell^{j-c_{i,\ell}}$: if the group has size $\ell^r$, the $\ell^r$th power of the chosen root is fixed, so descent gives $j-r\le c_{i,\ell}$. Each field is Galois over the rationals, again by inversion. By Chebotarev the relative cost is at most $\ell^{c_{i,\ell}-j}$. Summing over all sequences and all prime factors of $D$ costs less than one for sufficiently large $B$. Together with §2 this proves positivity. No mutual independence of the sequences is required.

## 4. Combining tests

One can use many odd conductors at once. Take a finite collection $D_j>3$ carrying the simple modules in [the character construction](one-sided-dyadic.md), and put $D=\operatorname{lcm}_j D_j$. Require $D\mid H_i(q)$ as before. The modules remain independent in $K_D$ provided their inflated characters lie in distinct binary Frobenius orbits. Indeed each simple module survives extension: a class killed by adjoining an abelian field would define a quadratic subextension of that field, hence would be invariant under every rational conjugation. A nontrivial simple character module has no such nonzero member. The surviving simple modules are pairwise nonisomorphic, so their sum is direct.

Apply §1 separately at each conductor. With $d_j$ the dimension and $b_j$ the orbit size there, the conditional proportion left unexcluded is at most
$$
 \prod_j\frac{1+b_j}{2^{d_j}},\qquad
 \text{or}\qquad 2^{-\sum_j d_j}\quad(a\ge2).
$$
Indeed a failure must pass every test, and §2 counts the product subset of the direct sum. The same zero-only factor applies at any $D_j$ for which $D/D_j$ shares a prime with $D_j$ or contains a square. This is an amplification rule for supplied modules. Increasing $D$ also shrinks the conditioning set. It does not establish a density-one assertion among all primes.

## Reproduction and scope

Run the two Python checks in this directory. From the [Lean project](../../lean/README.md) run the last command with its Mathlib installation.

~~~sh
python3 -B audit_one_sided_dyadic.py
python3 -B audit_rank_independence.py
# From working-notes/lean
lake env bash ../lucas-frontier/sieve/verify_rank_independence.sh
~~~

The same Lean run also verifies a [separate grid lemma](GridEvaluation.lean) used in the [earlier comparison](common-failure.md). Over a characteristic-two field with a primitive root of the grid order, any nonzero period after the indicated projections forces a binary word depending on two arcs to have been constant. See [the compiler output](grid-evaluation-lean.txt). No passage from a Lucas failure to these grid hypotheses is formalized in that file.

**Verification and sources.** The finite certificate is reproduced by [this Python script](audit_one_sided_dyadic.py). The independence and reciprocity arguments are paper proofs. The [Lean log](kummer-descent-lean.txt) records the algebraic descent step only. We use standard Kummer theory, Hilbert reciprocity and Chebotarev as in Neukirch, *Algebraic Number Theory*, the $S$-unit theorem, and the Brun–Titchmarsh inequality in the form $\pi(X;k,b)\le 2X/(\varphi(k)\log(X/k))$ for $(k,b)=1$, $X>k$ (Montgomery–Vaughan, *The large sieve*, 1973). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, audits and exposition. No priority claim is made.
