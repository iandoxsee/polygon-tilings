# Using all rank divisors to test a return

[Fourth powers at order six](deterministic-next.md) · [Earlier quadratic test](../sieve/two-routes.md) · [Finite checks](check_rank_divisors.py)

**Research draft for independent review.** Let $P,Q$ be coprime nonzero integers with nontorsion characteristic-root ratio. Put $U_0=0$, $U_1=1$, $U_{i+2}=P U_{i+1}-Q U_i$, and $\Delta=P^2-4Q$. A witness first divides at the indicated index, avoids $\Delta$ and occurs there to odd order.

Let $q>3$ be prime away from $PQ\Delta$, with first positive index $H$ divisible by an odd prime. Put
$$
 \chi=(\Delta/q),\qquad k=\operatorname{rad}(H),\qquad s=H/k,\qquad
 n=Hq^a,\quad t=sq^{a-1},\qquad a\ge1.
$$
Write $(\cdot/q)$ for the Legendre symbol. In particular $H\mid q-\chi$. The following tests use $d\ge1$ prime to $q$. There is **no need for $d$ to divide either neighbor of $q$**.

For a positive divisor $e$ of $k$, write $[e]$ for its residue modulo $d$ up to sign, including nonunits. Use the following parity tests.

* **A.** Every class $[e]$ occurs an even number of times among the divisors of $k$.
* **B.** In each class count only those divisors of $k$ that are **not fourth powers** modulo $q$. The set of classes with odd count must be stable under multiplication by $q$.

**Proposed theorem.** If there is no witness at $n$ and A holds, then

1. Every odd prime $l\mid Q U_{td}$ satisfies $(\chi q/l)=1$. In particular if $q\equiv\chi\bmod4$, these primes are squares modulo $q$. This works for both split and inert returns, with no parity assumption on $Q$.
2. Suppose $\chi=1$, some prime $r>3$ divides $H$, and either $Q$ is odd or $8\mid Q^t$. If B also holds, **every prime dividing $2Q U_{td}$ is a fourth power modulo $q$**. This part uses the earlier written argument on the quartic field.

Since $U_{sd}\mid U_{td}$, each obstruction at the shorter term eliminates all exponents covered by the hypotheses. For instance the following two nonreal examples work for every $a\ge1$.

| $(P,Q)$ | $q$ | $H$ | $d$ | Term | Obstruction |
|---|---:|---:|---:|---:|---|
| $(2,3)$ | 3911 | 489 | 9 | $U_9=73$ | $73$ is a nonsquare |
| $(1,3)$ | 12409 | 3102 | 15 | $U_{15}=2\cdot359$ | $359$ is a square but not a fourth power |

In the first row $q\equiv-1\bmod24$ is inert, and $q\equiv5\bmod9$. The divisors $1,3,163,489$ of $k$ give two copies each of the classes of 1 and 3. The primes of $2\cdot3\cdot5\cdot7\cdot11 P Q\Delta U_6$ all pass the quadratic test. In the second row $q$ splits, and $q\equiv4\bmod15$. The odd counts for B occur in the classes of 2 and 7, interchanged by 4. All primes of $2Q U_6$ pass the earlier fourth-power test. The examples isolate the indicated obstructions. Other methods might also prove the same rays.

## 1. Quadratic comparison

Write $\alpha,\beta$ for the roots. Under failure the signed homogeneous cyclotomic factor satisfies
$$
 C_n=\Phi_n(\alpha,\beta)=\chi qY^2,\qquad q\nmid Y.
$$
Here are the steps, including the sign check from [Complex Padé §3](../sieve/complex-pade.md). Modulo a prime $l$ dividing $C_n$, the roots are units and their ratio has order $n/l^{v_l(n)}$ by cyclotomic reduction. This order divides $l-1$ or $l+1$. Thus an index prime other than $q$ is impossible since it is smaller and would have to admit order divisible by $q$. At $q$, the first rank and odd-prime lifting give valuation exactly one. Every other prime in $C_n$ is primitive with unchanged valuation in $U_n$, hence contributes an even power. Each is $\pm1$ modulo $n$. Thus $Y^2\equiv1\bmod n$. At an odd prime $r\mid H$, write $n=r^j D$ with $r\nmid D$. The quotient of the homogeneous $\Phi_D$ at powers $r^j,r^{j-1}$ reduces to 1 by Frobenius and symmetry. Its denominator is nonzero since $q\mid D$ and $q>r+1$. This forces the sign by $q\equiv\chi\bmod r$.

Condition A implies $k\nmid d$. Otherwise $e=k$ is alone in its class among $e\mid k$. Thus $q\nmid U_{td}$ since $\alpha^t/\beta^t$ has order $k$ there. Primes $l\mid Q$ see the nonzero square $P^{\varphi(n)}$ in $C_n$.

For odd $l\mid U_{td}$ let $z=(\beta/\alpha)^t$ in the residue field of the roots. Then $z^d=1$, even at a repeated root. Put $m=kq$ and normalize
$$
 A_j(X+X^{-1})=X^{-\varphi(j)/2}\Phi_j(X)\qquad(j>2).
$$
These are integral polynomials. We have
$$
 C_n=Q^{t\varphi(m)/2}A_m(z+z^{-1}),\qquad
 A_m(z+z^{-1})=\prod_{e\mid k} A_q(z^e+z^{-e})^{\mu(k/e)}. \tag{1}
$$
The second identity is Möbius inversion. No factor on the right vanishes since $l\ne q$ and the order of $z$ is prime to $q$. Each lies in $\mathbb F_l$, as Frobenius fixes or inverts $z$. By A the exponents after grouping equal arguments are even, and $4\mid\varphi(m)$. Thus $C_n$ is a nonzero square modulo $l$, proving part 1 by the signed formula and quadratic reciprocity.

## 2. A comparison in a larger field

Assume the hypotheses of part 2 and failure. The [fourth-power draft §§1–3](deterministic-next.md) gives $q\equiv1\bmod24$ and the following data at degree four. Let $u$ generate $\mathbb F_q^\times$, let $J$ be the fourth powers and $I_j=u^jJ$. Write $L=\mathbb Q(\zeta_q)^J$, with generator $\sigma$ induced by $u$, and put
$$
 T_I(X)=X^{-|J|/2}\prod_{h\in I}(1-\zeta_q^h X),\qquad
 R_j(X)=\prod_{e\mid k} T_{e I_j}(X^e)^{\mu(k/e)}.
$$
The $T_I$ are invariant under inversion since $-1\in J$ and the factors pair off. The $R_j$ are the normalized polynomials of that draft, by the same inversion as in (1). For the algebraic number $z_0=(\beta/\alpha)^t$ the earlier argument gives
$$
 \frac{R_1(z_0)}{R_0(z_0)}=\theta^2,\quad \theta\in L,\qquad
 N_{L/\mathbb Q}\theta=-1.                                      \tag{2}
$$
The quartic condition there is automatic since $r$ is a square modulo $q$ by reciprocity. That argument already handles $2Q$. It uses finite-place unramifiedness and odd narrow class number. The correction that raising to $q$ fixes $\mathbb F_9$ when $8\mid q-1$ applies here.

Fix odd $l\mid U_{td}$. Let $w$ lift $z$ to a root of unity of the same order $d'\mid d$ at a chosen place over $l$. Take $K=\mathbb Q(w+w^{-1})$. Then $K\cap L=\mathbb Q$ since $q\nmid d'$ and $L$ is totally ramified at $q$. Use $\sigma$ also for the automorphism fixing $K$ in $LK$. The place of $K$ so chosen has completion $\mathbb Q_l$ since $l\nmid d'$ and $l\equiv\pm1\bmod d'$, by Frobenius on $z$. This includes $d'=1,2$.

**Claim.** There exist $\epsilon=\pm1$ and $\eta\in LK$ with
$$
 \frac{R_1(w)}{R_0(w)}=\epsilon\eta^2,\qquad N_{LK/K}\eta=1.       \tag{3}
$$
All values $T_I(w^e)$ are units above $l$, since $q\ne l$ and $q\nmid d'$. The $R_j(w)$ are also units above $q$. Indeed their product is $A_m(w+w^{-1})$, which can vanish modulo $q$ only at reduced order $k$, impossible because $k\nmid d$. Each $R_j$ is integral there by its normalized polynomial expression.

For the claim, use additive square classes of $LK$, with $\sigma$ acting on them. Write $h=1+\sigma$ in the binary group ring, so $h^4=0$ and $h^3=1+\sigma+\sigma^2+\sigma^3$ is the relative norm operator. Every prime of $k$ is a square modulo $q$ by reciprocity and $q\equiv1\bmod8$. Thus $eI_0$ is $I_0$ or $I_2$. Set $b_e=0,1$ respectively. Then the class of the left side in (3) is
$$
 h\sum_{e\mid k}(1+b_e h^2)[T_{I_0}(w^e)].
$$
Condition A kills the unweighted sum. Condition B and the norm formula for $T_I$ leave the class of
$$
 \prod_{[e]\in B_*} A_q(w^e+w^{-e}),                             \tag{4}
$$
where $B_*$ is the set of odd-count classes from B **modulo $d$**, before projecting to $d'$. This set is a union of orbits under multiplication by $q$.

On each orbit start with $v=w^e$. If $v=1$ the contribution is a power of $q$, a square in $L$ since its quadratic subfield is $\mathbb Q(\sqrt q)$. Otherwise, on an orbit of length $j$, the product telescopes to
$$
 v^{-(q^j-1)/2}\frac{1-v^{q^j}}{1-v}.
$$
This is $\pm1$, because $v^{q^j}=v$ or $v^{-1}$. Thus (4) is a square up to sign. Finally $R_1(w)=\sigma R_0(w)$ and $\sigma$ is inertia above $q$, so the ratio reduces to 1 there. The relative norm of $\eta$ squares to 1, and reduces to $\eta^4\equiv1$ there, proving the claim.

At the chosen place of $K$ above $l$, the conjugate ratios in (2) and (3) agree modulo $l$ at every place of $LK$ above it, since both are trace expressions with the same reduced trace and unit denominators. Hence $x=\theta/\eta$ satisfies $x^2\equiv\epsilon$ there and $N_{LK/K}x=-1$. Let $f$ be the residue degree in $L$ over $l$. If $f$ were even and $\epsilon=1$, the product of all four conjugates would reduce to $+1$ since signs repeat in each Frobenius orbit. For $\epsilon=-1$ and $l\equiv3\bmod4$, the conjugates pair to 1 by Frobenius. For $\epsilon=-1$ and $l\equiv1\bmod4$, each orbit contributes $(-1)^{f/2}$ and all four conjugates again give 1. This contradiction forces $f=1$, precisely $l\in J$.


## 3. Orders supplied by the rank alone

Here are two sufficient conditions for **both** tests in the split case. Each supplies A in the inert case too.

* Some prime $r\mid k$ has $r\equiv\pm1\bmod d$ and $q\equiv\pm1\bmod d$. Indeed pairing $e$ with $re$ for $e\mid k/r$ proves A and the shift in B is trivial.
* Let $G=(\mathbb Z/d)^\times/\{\pm1\}$ have order $M$ a power of two. It suffices that **at least $M$ distinct primes of $k$ are coprime to $d$**, with no further restriction on $q$ apart from coprimality.

To prove the second assertion, use the permutation action of $G$ on **all** residue classes up to sign, including nonunits. Write $T_r$ for multiplication by $r$ and work over the binary field. A product of $M$ factors $1+T_r$, with $r$ prime to $d$, is zero. Indeed in the group ring of the abelian 2-group $G$ decompose $G$ as a product of cyclic groups of orders $M_i$. With variables $X_i$ equal to one plus the corresponding generators, $X_i^{M_i}=0$. Each difference has zero constant term, while the maximal degree of a nonzero monomial is at most $\sum_i(M_i-1)\le M-1$.

Choose $M$ such primes and first fix the part of $e$ from all remaining primes. Summing over the chosen primes applies exactly those $M$ differences to its class, giving A. For B, the weight $b_e$ adds modulo two across prime factors since these primes are squares at $q$. The contribution of the fixed part again vanishes. Each chosen prime contributes a translate of a product with $M-1$ differences, killed by the additional difference $1+T_q$. This gives the invariance in B.

In particular $d=2^h$ for $h\ge2$ is available once $H$ has at least $2^{h-2}$ distinct odd prime divisors. There is no bound on $h$ in this implication. At $d=8$ only two odd rank primes are needed.

**A test independent of the coefficients.** If both $d=l-1,l+1$ work for an odd prime $l\ne q$ with $q\nmid(l^2-1)$, apply the argument directly to the reduced root ratio at $l$. When $l\nmid Q$ the ratio to power $t$ has order dividing one of these two integers, including order one at repeated roots. The proofs used just this order property. Thus under the split hypotheses of part 2 failure forces all the following fourth powers modulo $q$.

| Prime tested | Sufficient additional hypothesis | Orders used |
|---:|---|---|
| 5 | None | 4 and 6 |
| 7 | Two distinct odd primes divide $H$ | 6 and 8 |
| 11 | Three distinct odd primes divide $H$ | 10 and 12 |

Here $q\equiv1\bmod24$ is already necessary. For 5, the prime $r>3$ in $H$ suffices at both orders. For 11, omitting either 5 or 3 still leaves at least two odd primes. The same table for the quadratic condition of part 1 holds under the corresponding support assumptions including $r>3$, whenever $q>11$. These are joint tests on $q,H$. No a priori distribution of actual ranks is needed.

## 4. Checks and limitations

Run `python3 -B check_rank_divisors.py` with Python 3.10 or later. The script checks the ranks by modular recurrence, verifies the two obstructions, and recomputes 154 sufficient tests from §3. It also constructs the four reference values by multiplying $\Phi_k(w\zeta_q^h)$ directly over cosets and normalizing, in finite fields containing the required roots. There were 160 A cases and 152 satisfying A and B, including four with nonempty odd-count sets outside the two neighbors and three with a negative sign in (4).

The [separate integer audit](audit_rank_divisors.py) checks 2,280 nonzero square reductions in (1) using Lucas recurrences and Möbius products, including both neighbors and nonunit classes. These are finite comparisons of identities. They do not prove the class field input or the passage to arbitrary orders. The argument does not ensure that any available term has a prime failing the test. Even complete success at returns would leave the untwisted square case of Granville's question open.
