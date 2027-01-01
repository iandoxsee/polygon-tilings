# Using many factors of the order at once

[Previous single-prime theorem](common-order.md) · [Finite tests](check_rough.py) · [Run log](rough-checks.txt) · [Complementary coefficient sieve](box-sieve.md)

**Research draft for review.** At almost every prime level $p$, one composite subgroup can handle **arbitrary lists drawn from a common pool** containing almost every smaller prime. Smaller primes in that pool can also divide the index with any exponents. This is unconditional as a sign result, using the projective inputs of [Five ratios](five-ratios.md). A fixed small multiplier can lie in the excluded set. We separate the extra hypothesis used to handle prescribed lists in §4. No all-index or Lean claim is intended.

## 1. Composite subgroup criterion

Use $T_m$ and the tests $\delta_t\prod_{s\in S}\delta_s T_m$ from [One common order](common-order.md), for $t=2,4,8$ and $m$ odd. Fix $p\ge7$ dividing $m$. Let **any odd** $R>1$ divide $p-1$, and put $h=(p-1)/R$. Use the five-block rank test at index $h$, or the sufficient bound $p\ge10000h^3$.

Start with the external list $S$, adding $t$ itself when $t>2$. Partition the other primes of $m$ into retained primes $A$ and discarded primes $D$. Include each prime of $D$ once in the list, giving $W$. For each $s\in W$ put
$$
   e_s=\operatorname{lcm}_{q\in A}\operatorname{ord}_q(s),\qquad
   L_s=\frac{\operatorname{ord}_p(s)}
                {\gcd(\operatorname{ord}_p(s),e_s)}
$$
with empty lcm 1. If $R\mid L_s$ for every $s\in W$, the test succeeds. Thus for a fixed partition one can take the odd part of $\gcd(p-1,(L_s)_{s\in W})$ whenever greater than 1. A smaller odd divisor can be used too.

Indeed projecting away $D$ introduces exactly their differences. At the retained level replace each shift by its $e_s$th power, fixing all other coordinates. The resulting local cyclic subgroups all contain the unique subgroup of order $R$. Replace every difference by the same difference along a generator of that subgroup, using the finite geometric sum. A hypothetical miss would give $(1+\sigma)^{1+|W|}v=0$ on each section of the projective function $J$. Since $R$ is odd, $X^R+1$ is squarefree over the binary field, giving $(1+\sigma)v=0$. The five-block argument in [§§1–2 of the preceding proof](common-order.md) then applies unchanged. It only uses the index of the subgroup and its odd order. If $W$ is empty the miss already gives a constant on each section.

Two distinctions matter. The condition $s^h\ne1$ alone is insufficient at composite $R$. For every $l^a\parallel R$ we need $v_l(\operatorname{ord}_p s)\ge a+v_l(e_s)$. Also when $t=8$, cubing 2 can lose a factor of 3. Testing $t$ directly handles this.

For example at $p=151$, $p-1=2\cdot3\cdot5^2$. The separate order-3 and order-5 five-block criteria both fail. Order 75 gives index 2 and works for $t=2$ with any list from $5,7,11,13,17$ and any smaller index primes from that same pool, as long as the two lists are disjoint. At $p=196831$ take $R=98415=3^9\cdot5$, $h=2$. Here even the numerical bound applies. The orders of 3, 5 and 7 are respectively $196830,98415,98415$. Thus all three can be used at once for $t=2$ although the largest odd prime factor of $p-1$ is only 5.

## 2. A common pool at almost every prime

Write $L=\log\log p$, $Y=p^{1/\sqrt L}$, and factor
$$
 p-1=hR,\qquad h=\prod_{l\le Y,\ l\ \mathrm{prime}} l^{v_l(p-1)}.
$$
Except for a relative density zero set of primes, $h\le p^{1/4}$. In particular the cubic sufficient bound holds for all sufficiently large primes in this set of density one.

**Proof.** On $X<p\le2X$ we may use $Y_0=(2X)^{1/\sqrt{\log\log X}}$. Average the log of the small-prime part. For $l^j\le\sqrt X$ the Brun–Titchmarsh bound for $p\equiv1\pmod{l^j}$ and the prime number theorem give total mean
$$
            \ll\sum_{l\le Y_0,\ l\ \mathrm{prime}}
                          \frac{\log l}{l}\ll\log Y_0.
$$
For each $l$ all higher powers together cost at most $\log(2X)$ on the progression of the first power above $\sqrt X$. There are $O(\sqrt X)$ integers per progression, and $Y_0=X^{o(1)}$. Their contribution is $o(1)$. Markov and dyadic summation prove the estimate.

For such $p$, let the pool be the odd primes $s<p$ with $R\mid\operatorname{ord}_p(s)$. The number of omitted odd primes is bounded by
$$
       \sum_{l\mid R,\ l\ \mathrm{prime}}(p-1)/l
       \le p\sqrt L/Y.
$$
In fact $R$ contains full prime powers of $p-1$, and the bad residues for $l$ are the subgroup of order $(p-1)/l$. There are at most $\sqrt L$ such factors. Thus **all except $o(\pi(p))$ smaller odd primes can be used simultaneously**. With no retention, §1 proves the $t=2$ test for every index supported on $p$ and any subset of that pool containing no external multiplier. The exponent of $p$ is positive. The remaining exponents and the multiplicity of each external multiplier are unrestricted. For $t=4,8$ one additionally needs $R\mid\operatorname{ord}_p(2)$, since $3\nmid R$ for large $p$.

## 3. The pool stays large far below the index prime

Even among primes up to $Z=\exp(L^2)$ the fraction omitted is $O(\exp(-\tfrac12 L^{3/2}))$ for large $p$. This needs no estimate on short character sums.

Fix a bad subgroup of order $(p-1)/l$, $l>Y$. Let $M$ count the primes up to $Z$ in it and take $k=\lfloor\log(p-1)/\log Z\rfloor$. The products of $k$ primes among those $M$, with repetition, are distinct integers for distinct multisets, at most $p-1$, and remain in the subgroup. Thus
$$
                  (M/k)^k\le {M+k-1\choose k}\le (p-1)/l.
$$
The case $M=0$ is immediate. By the prime number theorem,
$$
 \log\frac{M}{\pi(Z)}\le
 O(1)+\log(k\log Z)+\frac{\log Z}{k}-\frac{\log Y}{k}
 \le -L^{3/2}+O(L).
$$
Indeed $k\sim\log p/L^2$, the floor loss is bounded by $\log Z/k$, and $\log Y/k\ge L^{3/2}$. Sum over the at most $\sqrt L$ subgroups. In particular almost every list of up to $\exp(L^{3/2}/4)$ primes sampled uniformly from the odd primes up to $Z$ lies entirely in the pool, by a union bound. This last assertion is about uniform lists, not the distribution of prime divisors of an integer.

## 4. Prescribed lists on a density-one set of prime levels under GRH

For each fixed finite list of prime multipliers, including 2, assume the generalized Riemann hypothesis for the Dedekind zeta functions of $K_{l,s}=\mathbb Q(\zeta_l,s^{1/l})$ for prime $l$ and each entry $s$. Then for almost every prime $p$ the entire fixed list has $R\mid\operatorname{ord}_p(s)$ for the $R$ in §2. This allows the three tests together and **arbitrary exponents** on $p$, alongside arbitrary additional primes from the pool. For fixed coefficients in the [two sign populations](common-order-count.md), include all prime factors of the coefficient invariant and 2 in the prescribed list. Any of those primes can be in the index or missing. This conclusion uses the separate arithmetic drafts.

Here are the details of the standard Hooley argument required for the extra assertion. Work on $X<p\le2X$. A bad $l$ exceeds $Y_1=X^{1/\sqrt{\log\log(2X)}}$ and satisfies $p\equiv1\pmod l$, $s^{(p-1)/l}\equiv1\pmod p$. Hence $p$ splits completely in $K_{l,s}$. For large $X$ we have $l\ne s$ and $[K_{l,s}:\mathbb Q]=l(l-1)$ by Eisenstein at a prime over $s$ in the cyclotomic field. Its log root discriminant is $O_s(\log l)$ by the polynomial discriminant of $X^l-s$ and the tower formula.

* For $l\le\sqrt X/\log^4 X$ use the GRH prime ideal theorem in its weighted form $\psi_K(x)=x+O(\sqrt x\log x\log(|d_K|x^{[K:\mathbb Q]}))$. A split prime contributes $[K:\mathbb Q]\log p$. Division gives $O_s(X/(l(l-1)\log X)+\sqrt X\log X)$ primes per $l$. The sum is $o(X/\log X)$.
* Up to $\sqrt X\log^2 X$ use Brun–Titchmarsh. The reciprocal sum of primes in the intervening interval is $O(\log\log X/\log X)$ by partial summation, so the same negligible total follows.
* Above that interval, $(p-1)/l\le2\sqrt X/\log^2 X$. Every bad $p$ divides the product of $s^j-1$ up to this bound on $j$. Its log is $O_s(X/\log^4 X)$, sufficient.

Sum over the fixed list. No independence between fields is needed. The GRH assumption is used only in the first bullet. Even the conditional conclusion permits infinitely many bad prime levels. The repository's [height theorem](../sieve/free-prime.md) already treats every sufficiently large index $Mp$ at **fixed** $M$ for fixed coefficients. The extra leverage here is over unrestricted exponents, changing partners and the sign test itself.

## 5. Checks and next obstacle

Run `python3 check_rough.py` from this directory, using Python 3.10+ with assertions. The [log](rough-checks.txt) compares rank at the composite order and at its largest prime factor. The finite survey strips only 2 and 3, using direct ranks in place of the analytic bound. Among 858 candidates through 10,000 with $R^3>p^2$, every rank reaches $5h-6$. In 463 cases multiple distinct primes contribute and no single factor alone meets the same size inequality. This does not imply that the single-factor finite rank tests all fail. A separate sweep checks repeated lists by direct floors.

The main unresolved issue is the order lost at a *specified* small multiplier. The product count in §3 allows that multiplier to be bad at many primes. A density-zero exceptional set of prime levels, even if established unconditionally for every fixed list, would still have to be treated for Granville.
