# One set of primes, every product

**Proof draft for independent review.** One finite set of tests can handle an infinite collection of indices. Adding another distinct index prime preserves the information needed for a contradiction. Increasing the exponent of a prime just permutes the tests.

Take nonzero coprime integers $P,Q$, roots $\alpha,\beta$ of $X^2-PX+Q$ with $\alpha/\beta$ of infinite order, and $\Delta=P^2-4Q$. Write $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$. A **witness** at $n$ is a prime outside $\Delta$ first dividing $U$ at $n$ and occurring there to odd valuation.

## Theorem

Fix a finite set $S$ of primes and $\epsilon>0$. Fix **either** coefficient to any nonzero integer. Among coprime choices of the other coefficient, a set of natural density one has the following property.

> There exists a set $\mathcal A$ of primes, containing $S$ and of relative natural density greater than $1-\epsilon$ among primes, such that **every** $n>2$ with all prime divisors in $\mathcal A$ has a witness.

The set $\mathcal A$ is given by finitely many congruence conditions and finitely many individual primes. One can require $2\in\mathcal A$. The density-one assertion holds in either direction along the integers. In particular fixing $P$ and letting $Q$ tend to positive infinity gives complex roots, and letting $Q$ tend to negative infinity gives real roots. Degenerate cases are omitted, a finite exclusion since a torsion ratio would give $P^2/Q\in\{0,1,2,3,4\}$.

For example, prescribe all primes up to 100 and $\epsilon=0.01$. For almost every eligible choice of the varying coefficient, one set containing those primes and more than 99% of the primes works at once for arbitrary powers, products of two comparable primes, and products of unboundedly many primes. The set depends on the coefficients. If one wants the **same** set for many coefficient choices, a single arithmetic progression of positive density suffices, by §5.

![Each prime difference preserves a nonconstant pattern around an odd cycle. Duplicate tests detect a possible old factor.](odd-orbit.svg)

**Limit.** We fix $S,\epsilon$ before taking coefficient density. We cannot intersect countably many density-one statements. Even a very small positive density of excluded primes can leave the permitted integers with density zero. [Granville's question in §7](https://arxiv.org/abs/1212.6306) requires every sufficiently large index for each fixed sequence. The [earlier density result on supports](all-supports.md) has a different quantifier order and applies to each fixed sequence.

## 1. The only possible extra odd factor

Write $m=\operatorname{rad}(n)$, $s=n/m$. Let $C_n=\Phi_n(\alpha,\beta)$, using the homogeneous cyclotomic polynomial. It is a nonzero integer by symmetry and the recurrence. Möbius inversion gives
$$
 C_n=\prod_{d\mid m}U_{sd}^{\mu(m/d)}. \tag{1}
$$
This holds also for $n$ even. If a prime $\ell$ divides $C_n$, it avoids $Q$ since one reduced root would otherwise be zero and the other a unit. The reduced ratio has order $n/\ell^{v_\ell(n)}$ by cyclotomic reduction. Indeed removing powers of $\ell$ leaves a cyclotomic polynomial of index prime to the characteristic, raised to a power. The order divides $\ell-1$ or $\ell+1$ since Frobenius fixes or exchanges the two roots.

For $\ell\nmid n$ the order is $n$, the roots are distinct and the first index is $n$. The valuation in $U_n$ is unchanged since no smaller cyclotomic factor contains $\ell$. Among odd primes of $n$ only the largest, say $q$, can divide $C_n$. For a smaller odd prime $\ell$ the order would be a multiple of $q>\ell+1$. Thus if there is no witness then
$$
 C_n=\pm2^e q^b y^2,\qquad e,b\in\{0,1\}. \tag{2}
$$
When $n$ has no odd prime take $b=0$ and omit $q$. This argument includes a prime of the discriminant, where the reduced order is one. It needs no exact return valuation.

## 2. The difference that persists

Choose an odd prime $r\notin S$ and $a\ge2$. Put
$$
 t=r^a,\qquad G=(\mathbb Z/t)^\times,\qquad h=1+t/r .
$$
Call a prime $p$ allowed at this step if
$$
 p\ne r,\qquad p^{r-1}\not\equiv1\pmod t . \tag{3}
$$
Each such $p$ generates a subgroup containing $h$. In fact $h$ has order $r$ and $p^{r-1}$ is a nontrivial member of the group of units equal to one modulo $r$. That group has order $r^{a-1}$ and a unique subgroup of order $r$ by cyclicity of the units at odd prime powers.

A bit is an element of $\mathbb F_2$. On functions $f:G\to\mathbb F_2$ put
$$
 D_p f(x)=f(x)+f(px).
$$
Suppose $f(hx)\ne f(x)$ for at least one $x$. Then **the same holds for $D_p f$**. Otherwise $D_h f$ would be invariant under $p$, by commutation, hence invariant under $h$. Around each $h$-orbit the sum of $D_h f$ is zero by cancellation. Since the length is odd, its constant value must be zero. That would make $f$ invariant under $h$.

Apply this argument once per distinct index prime. For every $n>2$ supported on (3),
$$
 F(x)=\Big(\prod_{p\mid m}D_p\Big) f(x)=\sum_{d\mid m} f(dx)
$$
is still nonconstant. In particular $F(su)=1$ for some $u\in G$, since $s$ is a unit. This is the only place where the size of the support might have mattered.

## 3. Turn the bits into tests at actual primes

For a nonzero residue $v$ at an odd prime $\ell$, write $[v]_\ell=0$ for a square and $1$ otherwise. We need, for each $u\in G$, a prime $\ell_u\equiv1\bmod8$ with each prime in $S$ a square unit there, and
$$
 [U_j]_{\ell_u}=f(uj)+c_u+(j-1)b_u\quad(j\ge1,\ r\nmid j) . \tag{4}
$$
All these terms must be nonzero modulo $\ell_u$. The constants $c_u,b_u$ can depend on the test. Under (4), taking bits in (1) gives
$$
 [C_n]_{\ell_u}=F(su).
$$
Indeed the constant occurs an even number of times. The signed sum of $sd-1$ with the Möbius weights is $\varphi(n)$, even for $n>2$. Therefore the linear term disappears as well.

It remains to find a common non-invariant $f$. Let $\zeta$ be a primitive $t$th root of unity with argument $2\pi/t$. In the abelian extension
$$
 K=\mathbb Q(\zeta,i,\sqrt2,\sqrt Q,\sqrt p\ (p\in S))
$$
omit $\sqrt Q$ if $Q$ is the varying coefficient. For $j\in G$ put
$$
 E_j=\frac{\zeta^j-\zeta^{-j}}{\zeta-\zeta^{-1}} .
$$
These are real nonzero elements depending only on the residue class. In particular $E_1=1$. The element $E_h$ is positive in the displayed embedding since $0<h/t\le4/9$. At the embedding $\zeta\mapsto\zeta^{(t-1)/2}$ the denominator in the sine ratio is positive, and the numerator is $\sin(h\pi-h\pi/t)<0$ as $h$ is even. Therefore $E_h$ is not a square in $K$. Any square root in $K$ would be real in the first embedding and hence in all embeddings, since complex conjugation commutes with every automorphism.

Adjoin all the $\sqrt{E_j}$ to $K$ to form $L$. This is Galois over $\mathbb Q$ since each conjugate of $E_j$ is $E_{uj}/E_u$ for some $u$. Choose $\tau\in\operatorname{Gal}(L/K)$ negating $\sqrt{E_h}$ and define $f(j)$ by
$$
 \tau\sqrt{E_j}=(-1)^{f(j)}\sqrt{E_j}.
$$
Then $f(h)\ne f(1)$. The Chebotarev density theorem for the conjugacy class of $\tau$ in $\operatorname{Gal}(L/\mathbb Q)$ gives a positive-density set of rational primes $\ell$. Discard finitely many primes of bad reduction, primes of the fixed coefficient, and primes in $S$. For each remaining $\ell$ choose a prime of $L$ above it with Frobenius exactly $\tau$. Thus $\ell$ splits in $K$, has $\ell\equiv1\bmod8$, and $[E_j]_\ell=f(j)$ by Euler's criterion in the residue field of $K$. The choice of a prime above $\ell$ specifies the reduction of $\zeta$.

For a shift $u$, prescribe the two reduced roots $\lambda\zeta^u,\lambda\zeta^{-u}$. If $Q$ is fixed take $\lambda=\sqrt Q$ and prescribe $P=\lambda(\zeta^u+\zeta^{-u})$. If $P$ is fixed take $\lambda=P/(\zeta^u+\zeta^{-u})$ and prescribe $Q=\lambda^2$. The denominators are nonzero because $\zeta$ retains odd order $t$. In both cases this specifies one residue of the variable coefficient modulo $\ell$, and
$$
 U_j=\lambda^{j-1} E_{uj}/E_u\pmod\ell
$$
gives (4). These tests have first index exactly $t$.

## 4. Why repeat a test?

An old factor $q$ in (2) might give exactly the nonzero pattern just found. Ask for $k+1$ distinct primes giving the **same shift** $u=1$, in addition to one for each other shift. All their bits for $C_n$ agree since the row constants have disappeared. These primes all make $-1,2$ squares, so (2) is impossible if $b=0$. If $b=1$ it implies $q$ has identical Legendre symbols at those $k+1$ primes. No test prime divides $C_n$ by (1) and (4).

Choose $a$ so large that every prime of $S\cup\{2\}$ passes (3) and $r^{1-a}<\epsilon/2$. This is possible since the fixed integers $p^{r-1}-1$ are nonzero. Enlarge $S$ by two. Choose $k$ so $2^{-k}<\epsilon/2$. Start with the primes satisfying (3). Outside $S$ delete all primes with identical symbols at the repeated tests. The primes of $S$ can be retained since they are square units at **every** test, making $b=1$ impossible for them too.

This gives $\mathcal A$. The first deletion costs relative density $r^{1-a}$ since exactly $r-1$ units modulo $t$ solve $X^{r-1}=1$. The second costs at most $2^{-k}$ by the Chinese remainder theorem and equidistribution of primes in reduced classes. The elementary contradiction now holds at every indicated index, even if $q$ divides the discriminant or returned from a much earlier term. No restriction on the sign of $C_n$ was needed.

## 5. How often the required tests exist

Each shift needs only finitely many primes. Take disjoint sublists of the primes from §3 with divergent reciprocal sum, one list for each required test including the repetitions. This is possible since a positive natural density among primes gives a divergent reciprocal sum by partial summation. For each prime on a list use the one prescribed residue for that shift. For a finite part $T$ of a list, the relative density of coprime coefficients avoiding every prescription on $T$ is
$$
 \prod_{\ell\in T}(1-1/\ell).
$$
Indeed all moduli are distinct and coprime to the fixed coefficient. The product tends to zero. There are only finitely many lists, so a density-one set of coefficients hits every list. This proves the theorem. To fix the tests in advance, choose just one prime from each list and impose all those congruences and coprimality by the Chinese remainder theorem, discarding any degenerate choices.

The field and the test primes can be large. This proof gives no practical upper bound for the first certificate. Its external inputs are the ordinary Chebotarev density theorem for a fixed finite Galois extension and the prime number theorem in fixed progressions. See [J.-P. Serre, *Quelques applications du théorème de densité de Chebotarev*, Publ. Math. IHÉS 54 (1981), 123–201](https://www.numdam.org/item/PMIHES_1981__54__123_0/). The progression case follows by applying the theorem to cyclotomic fields.


## 6. Small certificates from the seventh term

Here are two examples of the same mechanism that require no field construction or analytic input. Use $t=7$ and multiply by $h=2$, which has order three on the classes $1,2,4$ modulo sign. Allow all index primes
$$
 p\equiv 2,3,4,5\bmod7 . \tag{5}
$$
Every such prime acts as one of the two nonidentity rotations. For the two sequences shown, every $n>2$ supported on (5) has a witness if it has no odd index prime or its largest odd prime $q$ satisfies **at least one** of the following tests.

* $n/q^{v_q(n)}$ divides neither $q-1$ nor $q+1$.
* The symbols of $q$ at the first two test primes in the relevant row differ, or the symbols at all three test primes are $+1$.

| $P,Q$ | $U_7$ | Test primes in order | Three character words |
|---|---:|---|---|
| $37,5$ (real) | $2519077609$ | $281,5209,1721$ | $--+,\ --+,\ +-+$ |
| $22,225$ (complex) | $-14533721$ | $41,113,3137$ | $--+,\ ++-,\ +--$ |

For example, **every $2^a5^b11^c23^d>2$** works in the complex example, with arbitrary nonnegative exponents. More generally the second test alone permits taking all products of a prime set of density $(4/6)(5/8)=5/12$ for each row. This follows from the Chinese remainder theorem since four of the eight patterns have differing first symbols and one more is all positive. The prime two is included as well. The first test covers all pairs $p^a q^b$ for distinct odd primes in (5) with $p<q<2p-1$ and $a,b\ge1$, independent of the symbols of $q$. Indeed $q\pm1$ cannot be an even multiple of $p$ in this range.

To verify the table, the product of the three listed primes is $|U_7|$ and none divides $7Q\Delta$. Each gives order seven. At each test prime $\ell$, set $W=U_8$ modulo $\ell$, the common seventh power of the roots. The three signs are the symbols of $U_jW^j$ in order $j=1,2,4$. They are periodic modulo seven since $U_{j+7}=W U_j$, and invariant under negating $j$ since $U_{7-j}=-WQ^{-j}U_j$ and $W^2=Q^7$ makes $Q$ a square. Thus they define a bit function $f_\ell$ on the three classes. The $W^j$ correction cancels in (1) since $\varphi(n)$ is even.

With $g_\ell=f_\ell+\sum_x f_\ell(x)$, where the sum adds a constant bit, each nonconstant word now has two ones and one zero. Since $x,px,x/p$ run through the three classes, $D_p f_\ell(x)=g_\ell(x/p)$. The latter word still has even sum. Induction gives
$$
 [C_n]_\ell=g_\ell(s/m)
$$
with the quotient taken modulo seven. The first two words have the same exceptional position and the third has a different one. Thus the first two tests always agree and the three bits cannot all vanish. As all three primes are $1\bmod8$, (2) would require $q$ to occur and to have the same bit pattern. The first test excludes its occurrence by order and the second excludes its pattern. This proves both assertions.

## 7. Checks and remaining gap

Run [audit_odd_orbit.py](audit_odd_orbit.py) with Python 3. It checks the arithmetic examples directly against the recurrence and the character formula. The two rows give 1,736 character checks and 1,282 direct witness checks through index 1,500. The script also constructs two certificates of order nine by the Chinese remainder theorem, one for each sign of the discriminant, with 310 character checks. These checks are finite and separate from the proof.

[OddOrbit.lean](OddOrbit.lean) verifies the abstract odd-period cancellation, persistence for an arbitrary list of allowed differences and the existence of a detecting translated row after the linear term in (4) has been removed. With Lean 4.24.0 run the following in this directory.


```sh
{ lean --version; lean OddOrbit.lean; } | diff - odd-orbit.txt
```

The [log](odd-orbit.txt) includes five axiom checks. The [conditional witness formalization](orbit-witness.md) now carries the argument from the Legendre symbols and divisor product through to a strict Lucas witness. The arithmetic choice of shifts, construction of the tests, field theory and density arguments remain paper mathematics. No novelty claim is made.

The most direct obstruction to using this proof for Granville is that a prime $p\equiv1\bmod t$ makes $D_p$ identically zero. Every finite list of moduli still misses all primes congruent to one modulo their least common multiple. To go further one needs tests that can vary with the index, or information that survives this cancellation.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization, checking and exposition.
