# How often one prime handles the full list

[Algebra and exact criterion](common-order.md) · [Coefficient populations](coefficient-profile.md) · [Earlier density theorem](robust.md)

These are paper arguments for independent review. The analytic input about shifted primes is classical. The sign and Lucas conclusions inherit the dependencies of the linked arguments.

## 1. A positive proportion of prime levels, with every smaller prime allowed

For a prime $p$ write $r$ for the largest prime factor of $p-1$ and $h=(p-1)/r$. Take $\mathcal P$ to consist of primes satisfying all of the following.

* $r\ge5$ and $p\ge10000h^3$.
* Every integer $2\le s\le p^{1/3}$ satisfies $s^h\not\equiv1\pmod p$.
* No odd prime $q<p$ has **both** $q^h\equiv1\pmod p$ and $q\equiv1\pmod r$.

Then $\#\{p\in\mathcal P:p\le X\}\gg X/\log X$. Combined with [the deterministic argument](common-order.md), this proves the arbitrary-list theorem there.

**Proof.** We use Fouvry's theorem in the form quoted in [Agrawal, Kayal and Saxena, *PRIMES is in P*, Lemma 5.2 in this version](https://www.cse.iitk.ac.in/users/manindra/algebra/primality_v6.pdf). At least $cX/\log X$ primes $p\le X$ satisfy $r>p^{2/3}$ for an absolute $c>0$ and all sufficiently large $X$. The original reference is É. Fouvry, *Théorème de Brun–Titchmarsh, application au théorème de Fermat*, Invent. Math. 79 (1985), 383–407. We explain how to obtain the small extra margin needed here from that precise form.

On a dyadic interval $Y<p\le2Y$ discard those with
$$
                 p^{2/3}<r\le p^{2/3}(\log p)^2 .
$$
Then $h$ is even and lies between constant multiples of $Y^{1/3}/(\log Y)^2$ and $Y^{1/3}$. For each such $h$ the elementary upper-bound sieve for the two linear forms $v,hv+1$ gives
$$
 \#\{v\le 2Y/h:v,hv+1\text{ prime},\ hv+1>Y\}
       \ll \frac{Y}{h\log^2 Y}\left(\frac{h}{\varphi(h)}\right)^2.
$$
For detail, put $Z=2Y/h$ and sieve to $Z^{1/20}$. At primes not dividing $2h$ there are two excluded classes and at primes dividing $h$ just one. One may even omit the primes dividing $2h$. The dimension-two upper-bound sieve with level $Z^{1/2}$ has a uniform product bound by Mertens, since omitting primes only reduces the dimension bound on every subinterval. The remainder for squarefree $d$ is bounded by $2^{\omega(d)}$ from counting classes in an interval, so the summed error is $O(Z^{1/2}\log^{O(1)}Z)$. The product over odd primes of $1-2/\ell$ contributes $O(1/\log^2 Z)$, with the missing factors costing at most a constant times $(h/\varphi(h))^2$ by the convergent $O(1/\ell^2)$ correction. Both prime values under consideration exceed the sieving limit. This justifies uniformity in $h$. Using $h/\varphi(h)\ll\log\log Y$ and summing $1/h$ in the displayed range discards $O(Y(\log\log Y)^3/\log^2Y)$ primes.

For the remaining primes $h\le H=C Y^{1/3}/(\log Y)^2$, so the cubic bound holds for large $Y$. For each $h$ and $2\le s\le(2Y)^{1/3}$ a failure of the second condition forces $p\mid s^h-1$. There are $O(h)$ prime divisors above $Y$ by logarithms. The total number of possible exceptions is $O(Y^{1/3}H^2)=O(Y/\log^4Y)$.

Finally if a smaller prime violates the third condition, write $q=br+1$ with $1\le b<h$. Since $hr=p-1$,
$$
           hq\equiv h-b\pmod p,\qquad
           p\mid h^h-(h-b)^h.
$$
This **nonzero** integer again has $O(h)$ prime divisors exceeding $Y$. Summing over $b,h$ costs $O(H^3)=O(Y/\log^6Y)$. All three losses sum dyadically to $o(X/\log X)$. Subtract them from the global Fouvry count. This argument needs no version of the positive proportion theorem in short intervals or progressions.

## 2. One prime works across a growing range of changes

Choose **any** function $Z=Z(X)\ge2$ with $\log Z=o(\log X)$. For all but $o(X)$ integers $j\le X$, the odd radical of $j$ has a prime divisor $p>Z$ with the following property, simultaneously for all choices below.

* Keep $p$ and any subset of the other odd primes of $j$.
* Add any set of odd primes up to $Z$, and assign any positive exponent to each resulting prime to form $m$.
* Take any list $S$ of odd primes up to $Z$ absent from $m$. There is **no product or length restriction**.

Then the three sign tests of [§1 of the algebraic proof](common-order.md) all succeed at $m$. In fact the number of independently usable choices of $p$ tends to infinity in probability. This includes squarefree odd starting integers since they have positive density.

**Proof.** Put $Y=\max(Z^3,(\log X)^6)$ and count $p\mid j$ in $\mathcal P$ with $Y<p\le X^{1/4}$. Their expected number is
$$
 \mu+o(1),\qquad \mu=\sum_{Y<p\le X^{1/4},\ p\in\mathcal P}1/p
      \gg \log\left(\frac{\log X}{4\log Y}\right)-O(1)\ \longrightarrow\ \infty.
$$
This follows by partial summation using §1 and the usual upper bound for the number of primes at the lower endpoint. The variance is at most $\mu+o(1)$ by counting multiples of pairs, since the total floor error is $O(X^{1/2}/X)$. Chebyshev gives at least $\mu/2$ choices with probability tending to one.

For any such $p$, a larger prime $q\mid j$ could cause trouble only when $q\equiv1\pmod r$. The expected number of these ordered pairs is bounded by
$$
 \sum_{p>Y,\ p\in\mathcal P}\frac1p\sum_{1\le b\le X/r}\frac1{br+1}
       \ll \log X\sum_{k>Y} k^{-5/3}=o(1).
$$
Here $r>p^{2/3}$ follows from the cubic condition. Smaller primes are already handled by §1, and the newly added primes and all list entries pass the power test. The deterministic criterion now applies after every allowed change. In particular deleting any $o(\mu)$ prime divisors before choosing $p$ is harmless.

## 3. What this means for Granville

Use coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q>0$. A witness first divides $U_n$ at $n$, misses $\Delta$ and has odd valuation there. In the following two populations take $P$ even, $Q$ odd and use the odd squarefree part $\operatorname{sf}_o$.

| Population | $D$ |
|---|---|
| $Q>0$, with $4\mid P$ or $Q\equiv3\pmod4$ | $\operatorname{sf}_o(Q)$ |
| $Q<0$, with $2\parallel P$ | $\operatorname{sf}_o((-Q)(P^2/4-Q))$ |

Use the arithmetic drafts [Common quarter](../sieve/common-quarter.md), [Critical quarter](../sieve/critical-quarter.md) and [Low powers of two](low-turns.md). Their sufficient tests use the primes of $D$ missing from $m$. In the last draft the extra odd-index operator $1+\sigma_2+\sigma_4$ suffices whenever $\delta_8$ does, by multiplication by $1+\sigma_2$.

**Deterministic result.** For either population, take any $p\in\mathcal P$ larger than the cube of every prime in $D$. Every odd $m$ with largest prime $p$ works at **all** $n=2^a m$, $a\ge0$. In particular this gives the individual prime indices $p$, which a density-one statement over integers could miss entirely. For every fixed pair in the table the same set $\mathcal P$ works after a pair-dependent initial segment.

**Growing coefficient box.** Let $B=B(X)\to\infty$ with $\log B=o(\log X)$. In §2 use $Z=\max(2,B^{10})$. Then, for almost every starting $j$, every changed odd part as in §2 and every power of two work simultaneously for **all pairs in the table** with $|P|,|Q|\le B$. Indeed $D\le 2B^3$ and $n\ge p>Z^3$. Arbitrary new primes and lists may also be included up to $Z$ as specified there.

On the same indices include the earlier real-root classes with both coefficients odd, or $1\le v_2(Q)\le3$. For the first class and $v_2(Q)=1$ the cutoffs are absolute by the [census inputs](../census/README.md). For the remaining two valuations the [signed cutoff](../sieve/signed-cutoffs.md) uses a squarefree parameter at most $|Q|\max(1,\Delta)\le5B^3$ and a bound $12D(8\sigma(D))^3$. Even $\sigma(D)\le D^2$ gives $O(B^{21})$, below $p>B^{30}$ for large $B$.

Consequently the same typical starting indices work for an explicit set of **$(5/6+o(1))$ of all eligible signed pairs in the growing box**, by the [parity count](coefficient-profile.md). This statement concerns two growing variables. It makes **no** claim of an eventual all-index theorem on five sixths of the pairs. The earlier [All supports](../sieve/all-supports.md) result includes nonreal roots and a quantitative saving for a different range of changes and coefficient sizes.

## 4. Remaining obstruction and the cutoff 30

Granville asks for only finitely many failed indices for each fixed sequence. For the two populations above any unbounded sequence of failures with growing odd largest prime must eventually avoid $\mathcal P$ at that largest prime. More generally, every sufficiently large $p\in\mathcal P$ in such an odd part must have a **larger** partner $q$ in it with
$$
                    q\equiv1\pmod r,\qquad q^h\equiv1\pmod p.
$$
This follows by contraposition of the deterministic criterion. The case of a bounded prime set is covered for fixed sequences by the project's [fixed-support argument](../sieve/free-prime.md). The unresolved issue is an unbounded sequence of exceptional supports, possibly just individual primes outside $\mathcal P$.

The stronger goal fixes the cutoff 30 before choosing the coefficients. Keep the same coprimality and nontorsion assumptions, allowing nonreal roots. For **every** odd $m>30$ there are even positive $P$ and positive odd $Q$ in the first population for which the common quarter test misses identically at $m$. Choose a prime $s\equiv1\pmod{4m}$ by Dirichlet, $Q=s$ and $P=4(s+1)$. These are eligible real coefficients with $D=s$. The factor $1+\sigma_s$ kills the periodic word. This is a limitation of the sufficient test. For instance at $m=31$ take $(P,Q)=(1496,373)$. The [checker](check_common_order.py) confirms an actual witness despite the miss.

Thus even extending this sign method to all sufficiently large prime levels **for each fixed list** would leave a separate problem for the universal cutoff. The project's [all-coefficient reductions](../README.md) and [cyclotomic block test](../sieve/block-scan.md) are relevant there. A complementary arithmetic test needs to work when the coefficient primes reduce to 1 at the index. None of the counting estimates above excludes an individual counterexample above 30.
