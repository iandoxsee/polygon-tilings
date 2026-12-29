# An infinite set of index primes for every fixed Lucas sequence

**Proof draft for independent review.** Fix any nonempty finite family of pairs of coprime nonzero integers $P,Q$. In each pair let $\alpha,\beta$ be the roots of $X^2-PX+Q$ and assume their ratio $\gamma=\alpha/\beta$ has infinite order. Write $\Delta=P^2-4Q$,
$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j .
$$
A witness at $n$ is a prime outside $\Delta$ first dividing $U$ at $n$ and occurring there to odd valuation.

## Theorem

Fix also a nonempty finite list $\mathcal K$ of positive integers. There is a **single positive-density set of primes** $\mathcal A$, given by two reduced arithmetic progressions apart from finitely many primes, with this property. Every sequence in the family has a witness at every
$$
 n=kN,\qquad k\in\mathcal K,\quad N>1,\quad
 p\mid N\Longrightarrow p\in\mathcal A\quad(p\text{ prime}).
$$
There is no bound on the number of primes in $N$, their relative sizes or their exponents. The family can include both signs of $\Delta$. For any prescribed integer $B\ge1$, we can also require $p\equiv1\bmod B$ throughout $\mathcal A$.

The [extension with free residue classes](free-residues.md) also allows a different choice in which every reduced residue class of any prescribed modulus is represented at once.

For example, take **all** admissible pairs $|P|,|Q|\le100$ and every multiplier from 1 through 100. The same set of index primes works throughout the box, even for a product of two comparable primes. Its density may be very small. The construction is an existence proof, with a small explicit example in §6.

![Two different three-position character patterns survive every prime difference and every rotation.](three-cycle.svg)

**The idea.** In the [earlier argument](odd-orbit.md), we chose coefficients so the ratio of the roots had a prescribed small order at each test prime. With the sequence fixed we have no such freedom. Instead, at a test prime $\ell$, write the reduction of $\gamma$ as a product of two elements of coprime orders. We select index primes that fix one element under powering and act on the other by a cycle of length three. The three values we need to test then come from three fixed algebraic numbers. We can choose their quadratic characters by Chebotarev.

## 1. The reduction and the three bits

Take every prime of $\mathcal A$ larger than $\max(3,\max\mathcal K)$. Let $C_n=\Phi_n(\alpha,\beta)$ be the homogeneous cyclotomic factor and put $m=\operatorname{rad}(N)$, $s=N/m$. The identity
$$
 C_{kN}=\prod_{d\mid m}\Phi_k(\alpha^{sd},\beta^{sd})^{\mu(m/d)} \tag{1}
$$
follows from $\gcd(k,N)=1$ by cyclotomic factorization and Möbius inversion. Use $\Phi_1(X,Y)=X-Y$.

If there is no witness, then with $q$ the largest prime of $N$,
$$
 C_{kN}=\pm 2^e q^b y^2,\qquad e,b\in\{0,1\}. \tag{2}
$$
Indeed at a prime $l$ of $C_n$ neither root vanishes. The ratio of the reduced roots has order $n/l^{v_l(n)}$ by reduction of the cyclotomic polynomial. If $l\nmid n$, this is $n>2$, so $l$ avoids $\Delta$, divides no earlier term, and occurs to the same valuation in $U_n$ and $C_n$. If $l$ is an odd index prime below $q$, the order would be a multiple of $q$ yet divide $l-1$ or $l+1$ by Frobenius. This is impossible. This proof of (2) makes no assumption about the sign of $C_n$.

Let $r$ be a prime congruent to one modulo three and let $x$ have order three modulo $r$. Put $T=\{1,x,x^2\}$. We want every index prime $p\in\mathcal A$ to reduce to $x$ or $x^2$. For each sequence we seek two odd test primes $\ell$ with these properties.

* $-1$, $2$ and all primes of $\mathcal A$ are square units modulo $\ell$.
* The roots are distinct units in $\mathbb F_\ell$. For every $k\in\mathcal K$ and every product $j$ of primes of $\mathcal A$ (including 1), the values $\Phi_k(\alpha^j,\beta^j)$ are nonzero there. Their square or nonsquare bits depend only on $j\bmod r$.
* For each $k$, each of the two resulting words on $T$ has a unique entry differing from the other two. These exceptional entries lie in **different positions** for the two tests.

These conditions suffice. Write $f:T\to\mathbb F_2$ for a word, with one indicating a nonsquare, and $g=f+\sum_{a\in T}f(a)$, adding a constant bit. Then $g$ has two ones and a zero at the exceptional position. Since $a,ap,a/p$ exhaust the three positions,
$$
 f(a)+f(ap)=g(a/p).
$$
The same rule for the next prime just rotates $g$, since its sum is zero. Thus (1) gives bit $g(s/m)$, with division modulo $r$. At least one test gives a nonsquare, contradicting (2). In particular repetitions only change the position evaluated. The [Lean difference lemma](OddOrbit.lean) covers the general persistence phenomenon. The two-word formula used here follows directly from the three entries.

## 2. A supply of independent odd valuations

We recall the qualitative fixed-multiplier argument so this proof does not depend on quantitative height estimates. For each fixed $k$ and all sufficiently large primes $r$ there is an odd witness $w$ at $kr$.

Work in $F=\mathbb Q(\alpha,\zeta_k)$ with $\zeta_k$ a primitive $k$th root of unity, allowing $\zeta_1=1$. Exclude a fixed finite set $S$ of places containing the infinite places, those above $2kQ\Delta$, those ramifying over $\mathbb Q$, and the prime divisors of $\gamma^k-1$. Outside this set any prime ideal dividing $\gamma^r-\zeta_k$ gives order exactly $kr$ for $r>k$. The order after the $r$th power is $k$, and the only other possibility before powering was $k$ itself. Its valuation on $\gamma^r-\zeta_k$ equals that on $\gamma^{kr}-1$ by separability at $k$. This is the valuation of $U_{kr}$ at the rational prime below, since the extension is unramified there and $\beta,\alpha-\beta$ are units.

If infinitely many $r$ failed, $\gamma^r-\zeta_k$ would have even valuations outside $S$ for each failure. Such elements have only finitely many square classes in $F$. Their half-divisors outside $S$ represent classes of order dividing two in the finite ideal class group of the ring of $S$-integers. Within one such class, dividing out squares leaves only $S$-units modulo squares, a finite group by the $S$-unit theorem.

Pass to an infinite subsequence with fixed square class $d$ and $r\equiv b\bmod4$. Then
$$
 dY^2=\gamma^b X^4-\zeta_k,\qquad X=\gamma^{(r-b)/4}.
$$
The points are integral outside a fixed enlarged set, by the equation and the fact that $\gamma$ is an $S$-unit. The quartic has four distinct roots, so this smooth affine curve has genus one. Siegel's theorem gives finitely many such points, impossible since the $X$ are distinct. This proves the assertion. Compare the [effective version](free-prime.md).

Choose one sufficiently large $r\equiv1\bmod3$ for all the pairs and all $k$, with $r\nmid B$. Such primes exist by Dirichlet's theorem. We impose the additional lower bounds on $r$ in §4 at the same time.

## 3. Why the character choices are independent

Work on one sequence at a time. Let $F_0=\mathbb Q(\alpha)$ and $K=F_0(\zeta_8,\zeta)$, where $\zeta$ is a primitive $r$th root. For $k\in\mathcal K$ and $a\in T$ form
$$
 E_{k,a}=\Phi_k(\gamma\zeta^{a-1})
$$
using the ordinary one-variable polynomial. These are nonzero since $\gamma$ is not torsion. For $a\ne1$ each $E_{k,a}$ has a prime of $K$ at which its valuation is odd and the valuations of **all other entries**, including those with $a=1$, vanish.

Indeed take the witness $w$ from §2. Its reduced ratio has order $kr$, so $kr\mid w\pm1$. In particular $w\ge r-1$ and $w\ne r$. It is unramified in $K$, and for large $r$ it exceeds every multiplier. Fix a prime of $F_0$ above it. In the residue field, decompose $\gamma$ into components of orders $k,r$. Choose a prime above it in $K$ at which $\zeta^{a-1}$ cancels the component of order $r$. This is possible because $F_0(\zeta_8)$ is unramified at $r$ for large $r$, so intersects the totally ramified cyclotomic field $\mathbb Q(\zeta)$ trivially. The automorphisms fixing $F_0(\zeta_8)$ can therefore send the reduction of $\zeta$ to every primitive $r$th root.

At this place $\gamma\zeta^{a-1}$ has order $k$. For any other $a'$ the order is $kr$, larger than all the multipliers. Thus only the chosen entry vanishes. Its valuation is that of $(\gamma\zeta^{a-1})^k-1$, unchanged on raising the base to the additional power $r$ since $w\ne r$. The result is the valuation of $\gamma^{kr}-1$, odd by choice of $w$.

Consequently these classes for $a\ne1$ are independent in $K^\times/K^{\times2}$ even modulo the span of the $a=1$ entries. In the extension adjoining all their square roots we may prescribe the sign change of each of these roots independently while fixing every $\sqrt{E_{k,1}}$. This is the elementary quadratic case of Kummer theory.

## 4. Put the cycle in the correct place

The desired test primes must also satisfy, in a chosen reduction,
$$
 \ell\equiv1+r\bmod r^2,\qquad \gamma^{(\ell-1)/r}=\zeta . \tag{3}
$$
For large $r$, $\gamma$ and $\zeta$ have independent classes in $K^\times/K^{\times r}$. To check this, $\gamma$ is not an $r$th power in $F_0$ for large $r$, since in the finitely generated group of units outside a fixed finite set of places its free part is nonzero. Any possible root belongs to that same group. In a relation $\gamma^i\zeta^j\in K^{\times r}$ take norms to $F_0$. The norm of $\zeta$ is one and $r\nmid[K:F_0]$, giving $r\mid i$. Then $r\mid j$ too, since $K$ cannot contain a primitive $r^2$th root by degree.

Accordingly $K(\zeta_{r^2},\gamma^{1/r})$ has degree $r^2$ over $K$. With $\zeta_{r^2}^r=\zeta$, take the automorphism multiplying both chosen radicals by $\zeta$. Its restrictions are compatible with any sign choices in §3, since the two extensions are Galois over $K$ of coprime degrees.

Extend the resulting automorphism to a Galois closure over $\mathbb Q$ and use Chebotarev for its conjugacy class. We may choose infinitely many rational primes $\ell$ and a place over each giving that exact Frobenius. Omit the finitely many primes of ramification, bad reduction or vanishing entries. These primes split in $K$, hence are one modulo eight, and (3) follows by applying Frobenius to the two radicals. The sign change of $\sqrt{E_{k,a}}$ is precisely the quadratic character of $E_{k,a}$ in $\mathbb F_\ell$.

Choose two distinct such primes per sequence. For the first, require a negative sign only at $a=x$ for each $k$. For the second, require it only at $a=x^2$. This can be done simultaneously for all $k$ by §3. Different sequences can use separate primes.

## 5. The same progressions work for the entire family

For each chosen test put $c_\ell=(\ell-1)/r$. Take
$$
 M=\operatorname{lcm}\bigl(2,B,\ell,c_\ell\ \text{for all chosen tests}\bigr).
$$
By (3), $c_\ell\equiv1\bmod r$, so $r\nmid M$. Take primes $p$ satisfying
$$
 p\equiv1\bmod M,\qquad p\equiv x\ \text{or}\ x^2\bmod r
$$
above the cutoff in §1. These two reduced classes give relative natural density $2/\varphi(Mr)$ by the prime number theorem in arithmetic progressions.

At each test, for every product $j$ of such primes,
$$
 \gamma^j=\gamma\zeta^{(j-1)/c_\ell}=\gamma\zeta^{j-1}\quad\bmod\ell.
$$
Here the first exponent uses ordinary integer division, and the second equality uses $c_\ell\equiv1\bmod r$. If $j\equiv a\bmod r$, it follows that
$$
 \Phi_k(\alpha^j,\beta^j)=\beta^{j\varphi(k)}E_{k,a}\quad\bmod\ell.
$$
Since $j$ is odd, the scalar adds a constant bit to the whole word, even for $k=1,2$. This preserves its exceptional position. Finally every variable index prime is one modulo each test prime, so the possible old prime in (2) is a square there. This proves all three properties of §1 and the theorem.

## 6. A small example with complex roots

Take $P=1,Q=2$ and $k=1,2,3$. Allow all primes $p$ satisfying
$$
 p\equiv1\bmod60,\qquad p\equiv2,4\bmod7,\qquad
 (p/29)=(p/421)=1 .
$$
Here the last two symbols are Legendre symbols. These primes have relative density $1/192$ by the Chinese remainder theorem, since $\varphi(420)=96$. In particular one may take any nonempty product of 3061 and 3301, with arbitrary exponents, then optionally multiply by two or three.

The following direct certificate bypasses §§2–5. The two test primes are $1\bmod4$ but $5\bmod8$. We do not need two to be a square since $2\nmid C_{kN}$ here. In fact the odd part of $kN$ exceeds three, impossible as a reduced order at two.

Each column below lists the Legendre signs of $\Phi_k(\alpha^j,\beta^j)$ for $j\equiv1,2,4\bmod7$ in that order. Together with the column labels, $j\equiv1\bmod60$ ensures the exponents of the reduced roots are determined modulo $\ell-1$.

| $\ell$ | roots | representatives modulo $\ell-1$ | $k=1$ | $k=2$ | $k=3$ |
|---|---|---|---|---|---|
| 29 | 8, 22 | 1, 9, 25 | $-++$ | $++-$ | $++-$ |
| 421 | 177, 245 | 1, 121, 361 | $+-+$ | $+--$ | $+--$ |

The exceptional positions differ in every column, as required. For example at $k=1$ the two normalized words $g$ are $011$ and $101$. At least one always detects a nonsquare. This proves the example.

## Checks, inputs and limitations

Run [audit_three_cycle.py](audit_three_cycle.py) with Python 3. It verifies the certificate, tests 1,872 pairs of character values and checks 12 instances of the witness conclusion directly by recurrence. The finite computations are separate from the proof.

We use Siegel's finiteness theorem for $S$-integral points on a smooth affine curve of positive genus over a number field, the $S$-unit theorem, finiteness of the ideal class group, Kummer theory over a field containing the relevant roots of unity, and Chebotarev for a fixed finite Galois extension. For the classical inputs see J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapter IX, for Siegel's theorem, [the Stacks Project on Kummer extensions](https://stacks.math.columbia.edu/tag/09I6), and [Serre on Chebotarev](https://www.numdam.org/item/PMIHES_1981__54__123_0/).

This is a paper proof and makes no claim of priority. The new point relative to [our earlier draft](odd-orbit.md) is the use of the fixed ratio times a root of unity to supply the tests for **every** admissible pair. We lose control of how large the prime density is. Neither the set of primes nor its modulus is uniform as the finite family or multiplier list grows. The [Granville conjecture, §7](https://arxiv.org/abs/1212.6306) still requires a witness at every sufficiently large index for each fixed sequence.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, checks and exposition.
