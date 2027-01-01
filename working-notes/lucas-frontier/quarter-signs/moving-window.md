# Detecting ordinary squares inside every fixed progression

[Lean witness criterion](MovingFace.lean) · [Change of variable](TorusWord.lean) · [Simple zero](TorusZero.lean) · [Second moment](WindowWitness.lean) · [Why bounded tests stop](FiniteBlind.lean) · [Independent audit](audit-window.py)

**Research draft for independent review.** We study the Lucas sequence $U_0=0,U_1=1,U_{i+2}=P U_{i+1}-Q U_i$ with nonzero coprime integer coefficients, $\Delta=P^2-4Q\ne0$ and $U_i\ne0$ for $i>0$. A witness at index $n$ is a prime outside $\Delta$ occurring first there and with odd multiplicity. Both signs of $\Delta$ are allowed.

The [rank test](exact-route.md) can leave an entire progression untouched. We prove a quantitative result **inside** any such fixed progression. It concerns how often *small prime tests themselves certify witnesses*, including for a prime index, for arbitrary growing multipliers and for varying coefficients. The [eventual theorem](effective-granville.md) alone gives no such test guarantee. The exceptional set below may be nonempty. This is not a proof of the universal cutoff at 30.

## 1. Statement

There is an absolute constant $c>0$ with the following property. Let $X$ be sufficiently large, $Y=\lfloor X^{1/6}\rfloor$, and take **any** progression
$$
 q=B+Ak,\qquad 1\le k\le X,\qquad 1\le A\le X^{100}
$$
of positive integers, with arbitrary starting point. Except for $O(X^{1-c})$ **prime** values $q$, the following holds simultaneously for all
$$
 1\le m\le X^c,\qquad |P|,|Q|\le X^c
$$
with admissible coefficients. There is a witness at $mq$. More precisely, for each of the four square candidates defined below, at least one eighth of **all** primes $\ell\in[Y,2Y)$ detect a nonsquare. The witnesses and the detecting primes need not be common to the data.

Alternatively fix **one** admissible pair, allowed to vary with $X$, with
$$
 \log(2+|P|+|Q|)\le X^c .
$$
The same bound holds simultaneously for all those multipliers, uniformly per pair. The first assertion takes a union over coefficient pairs in a smaller box.

The result is an absolute count of uncertified primes, also valid for sparse progressions. For fixed coprime $A,B$, the prime number theorem in progressions gives relative density one. No assertion on the relative proportion in arbitrary short or sparse intervals is intended. The power $100$ may be replaced by any fixed constant. Our proof does not optimize $c$ or give a practical threshold.

**Why this is different from a count of failures.** The previous [interval result](smooth-periods.md) treats specified root classes and numbers of prime factors, with powerful uniformity in the exponents. The [coefficient sieve](box-sieve.md) varies coefficients on lines. Here the varying prime occurs once. The multiplier can have arbitrary repeated factors, and for the smaller box *one* set of prime positions works across the entire box. We also give a local sign distribution at one new prime in §6. Neither the effective height theorem nor a global class-number calculation is used.

## 2. Four candidates and a limitation

Put $M=\operatorname{rad}(m)$, $w=m/M$ and $V_i=\alpha^i+\beta^i$ for the characteristic roots. Use the signed integer
$$
 F_m(q)=\prod_{j\mid M} U_q(V_{wj},Q^{wj})
       =\prod_{j\mid M} U_{qwj}/U_{wj}.
$$
Take prime $q\ge13$ above $M$. By [movingNecessary](MovingFace.lean), failure implies an integer square among
$$
                 F_m(q),\quad -F_m(q),\quad qF_m(q),\quad -qF_m(q).       \tag{1}
$$
Indeed sample at stride $w$ using the shared prime support. Apply the [one-square theorem](OneSquare.lean) at $Mq$. The only possible index correction is $q$, by uniqueness since $M<q$. The sign is left free. A nonsquare residue for each candidate suffices, even at four different primes. There is no assumption that a return occurs or that it does not. The products make sense for all positive integer arguments, including composites used in the averages.

**An obstruction to any fixed cutoff for this local test.** For any $L$ take $q\equiv1\bmod (L^2)!$. Every prime $\ell\le L$ sees $F_m(q)=1$ in its field, for every pair and multiplier. For a sampled recurrence with second coefficient a unit, the state map on pairs is invertible and has orbit length at most $\ell^2$. Otherwise the term is a $(q-1)$st power of a unit. This is [finiteBlind](FiniteBlind.lean). The modulus is deliberately loose. For a fixed pair and $m$, all sufficiently large prime $q$ have no correction, since they avoid $U_m$ and $\Delta$. By including every rank-$m$ prime and $2m$ in the chosen congruences one can arrange that the earlier rank tests also give no contradiction.

Even checking the real sign need not end this obstruction. For real roots every factor in the displayed product is positive at odd $q$. For nonreal roots write $\alpha=\sqrt Q e^{i\theta}$. The angle $\theta/\pi$ is irrational by admissibility. If $q\theta$ modulo $2\pi$ is sufficiently close to $\theta$, every quotient of sines is positive. Vinogradov's prime equidistribution theorem in a fixed reduced progression (by additive filtering) gives infinitely many such primes. This last observation concerns one fixed pair and multiplier. It does not enter the counting proof.

## 3. Many large ranks, uniformly in the coefficients

We need a gap in the divisors of the two neighbors of a prime. We give details so uniformity in both the field and the coefficients can be checked. All logarithms are natural. Choose a sufficiently small **fixed** $\delta>0$. Limits in $Y$ come before decreasing $\delta$.

**Shifted-prime lemma.** Apart from a proportion tending to zero as $\delta\to0$ in upper limit as $Y\to\infty$, neither of $\ell-1,\ell+1$ has a divisor in
$$
 [Y^{1/2-\delta},Y^{1/2+\delta}]
$$
for primes $Y\le\ell<2Y$.

Fix one sign, set $N=\ell\pm1$, $z=Y^\delta$, $D=\log(1/\delta)$. Use the uniform probability measure on the primes of this interval.

* The product of prime powers of $N$ supported on primes $\le z$ exceeds $Y^{\delta^{0.95}}$ with probability $O(\delta^{0.05})+o(1)$. Indeed the expected logarithm from powers $p^a\le\sqrt Y$ is $O(\sum_{p\le z}\log p/(p-1))=O(\delta\log Y)$ by Brun–Titchmarsh. For larger powers use only the first power of each $p$ exceeding $\sqrt Y$, costing $O(\sqrt Y)$ integers per $p$ and at most $\log(3Y)$ weight per integer. Apply Markov. Also the chance of any repeated prime above $z$ is $o(1)$ by counting multiples of $p^2$.
* Except with probability $O(1/D)+o(1)$ there are at most $1.2D$ larger prime factors. Count first the primes $z<p\le Y^{0.15}$ dividing $N$. The first two moments agree up to $o(1)$ with the independent indicators of probabilities $1/(p-1)$ by Bombieri–Vinogradov, since each modulus in the expansion is at most $Y^{0.30}$, with multiplicity at most two. The mean is $D+O(1)$ by Mertens and the variance $O(D)$. At most seven additional primes exceed $Y^{0.15}$. Chebyshev gives the assertion for large $D$.

If a central divisor exists, one of it and its complement in $N$ has at most $0.6D$ larger prime factors. Remove its small part. What remains is a product $b$ of $k$ distinct primes above $z$, with $1\le k\le0.6D$ and
$$
                Y^{1/2-h}\le b\le Y^{1/2+h},\qquad h=3\delta^{0.95}.
$$
The constants cover the factor $N/Y$ for large $Y$. For small $\delta$, $b<Y^{0.7}$. Brun–Titchmarsh bounds the probability of divisibility by $b$ by $O(1/\varphi(b))=O(1/b)$ uniformly, since $k$ is bounded for fixed $\delta$ and all factors exceed $z$.

Hold the $k-1$ smaller primes fixed. The logarithm to base $Y$ of the largest is at least $(1/2-h)/k$ and lies in an interval of length $2h$. Its reciprocal weight is $O(kh)+o(1)$ by Mertens, uniformly in the other primes. Summing the other reciprocals and forgetting distinctness after dividing by $(k-1)!$ gives an upper bound
$$
 \ll h\sum_{1\le k\le0.6D} k\frac{(D+O(1))^{k-1}}{(k-1)!}+o(1)
 \le \exp\{[-0.95+0.6(1-\log 0.6)+o_D(1)]D\}+o_Y(1).
$$
The exponent coefficient is negative. This proves the lemma by a union bound over the two signs. The analytic inputs here are the classical Brun–Titchmarsh inequality, Bombieri–Vinogradov for moduli up to $Y^{0.30}$ with an arbitrary logarithmic saving, and the prime number theorem and Mertens estimates.

**Consequence.** Fix $\delta$ small enough that the two-sided loss is below one tenth eventually. For any one admissible pair with $\log(2+|P|+|Q|)\le Y^\delta$, discard primes dividing $2Q\Delta$, and primes dividing any $U_j$ for $1\le j\le Y^{1/2-\delta}$. These discards cost $O(Y^{1-\delta}/\log Y)$ by the recurrence bound $\log |U_j|\le j\log(2+|P|+|Q|)$ and nonvanishing. At each remaining prime let $\alpha,\beta$ also denote the reduced roots, and put
$$
 \gamma=\alpha/\beta,\quad d=\operatorname{ord}(\gamma),\quad
 N=\ell-(\Delta/\ell).
$$
The order divides $N$ by Frobenius. Since $d$ is the first positive zero index, the shifted-prime lemma leaves a set of primes with
$$
                           d>Y^{1/2+\delta}.                 \tag{2}
$$
Both split and nonsplit primes are retained. No distribution theorem in a varying discriminant is needed.

## 4. A short conditional average

Fix a prime satisfying (2), $m\le Y^{\delta/30}$, and write $\chi$ for the quadratic character modulo $\ell$, extended by zero. For either sign define two functions of positive integers, zero on even inputs and on odd inputs given by
$$
             f_\ell(q)=\chi(\pm F_m(q))
             \quad\text{or}\quad
             f_\ell(q)=\chi(\pm q F_m(q)).
$$
They have common period $L_\ell=4\ell N$. This is a period of the **symbols**. The underlying residue need not repeat.

For any $g\mid L_\ell$ with $g<\ell$, the absolute mean on any class modulo $g$ over a full period is
$$
                    \ll m^2 g\,Y^{-\delta}.                  \tag{3}
$$
In the second case the mean is zero. We give the verification.

Use the split multiplicative group if $\Delta$ is square modulo $\ell$, otherwise the norm-one subgroup of $\mathbb F_{\ell^2}^\times$. Call this group $T$, cyclic of order $N$. For $q=q_0+4gt$ put $z=\gamma^{2gt}$. Write $J_m=\{wj:j\mid M\}$ and $S=\sum_{i\in J_m}i\le m^2$. Then
$$
 F_m(q)=Q^{2gt S}\,W(z),\qquad
 W(z)=\prod_{i\in J_m}
 \frac{(\alpha^{q_0}z)^i-(\beta^{q_0}/z)^i}{\alpha^i-\beta^i}.     \tag{4}
$$
This follows by factoring the common scalar $Q^{2gt}$ from $\alpha^q,\beta^q$ and using Binet. The denominators are nonzero since $i\le m<d$. The scalar is a nonzero square in the **ground** field. [changeWord](TorusWord.lean) checks the identity over arbitrary fields. At a shift of $4N$ the argument returns to its original value, proving the period statement for the first symbol. The second is its product with $\chi(q)$, so CRT gives the zero mean when $\ell\nmid g$.

For the first symbol refine to classes modulo $4g$, taking the average over a common multiple of $4g$ and $L_\ell$. On an odd class the argument $z$ ranges uniformly over a subgroup of order $h=d/\gcd(d,2g)$. Put $b=N/h$. The subgroup average equals the average of $\chi(W(u^b))$ over $u\in T$.

Here are the details justifying Weil's bound in this application.

1. In the nonsplit case choose $\rho\ne0$ with $\rho^\ell=-\rho$. The map $u=(x+\rho)/(x-\rho)$ identifies the projective line over $\mathbb F_\ell$ with $T$, including $u=1$ at infinity. Conjugation in the coefficient field inverts this function and exchanges $\alpha,\beta$, negating numerator and denominator together in each factor. Thus the pulled-back rational function is over $\mathbb F_\ell$. In the split case simply use the coordinate $u$ on the multiplicative group.
2. Over the algebraic closure choose a nonzero $u$ for which $\gamma^{q_0}u^{2b}$ is primitive of order $m$, including order one when $m=1$. The factor at $i=m$ vanishes simply since $\ell\nmid 2bm$. Every other $i$ is strictly smaller and cannot vanish. This remains true after the fractional linear change of coordinates. [simpleTop](TorusZero.lean) formalizes the nonzero derivative after clearing monomials, given the order condition. Consequently the rational function cannot be a constant times a square over the algebraic closure.
3. Its total number of zeros and poles with multiplicity is $O(bS)$, by clearing the Laurent denominators in (4). The classical quadratic Weil bound for a rational function which is not geometrically a square gives a sum $O(bS\sqrt\ell)$, allowing for removed points. Equivalently clear denominators by a square and apply the polynomial character bound, changing at most $O(bS)$ terms. Divide by $N$ and use $h\ge d/(2g)$ to obtain (3).

For a prime input $q>3Y$, every symbol under consideration is nonzero. Indeed $d<q$ so $d\nmid qi$ for $1\le i\le m$. This matters when using a large positive average to detect a missed test.

## 5. Independence up to shared factors

Write $G=Y^{\delta/4}$. From the primes in (2) discard those with $a_\ell=\gcd(A,L_\ell)>G$. There are $o(Y/\log Y)$ of these. Indeed $A\le X^{100}$ has $Y^{o(1)}$ divisors by the standard divisor bound. Only $O(1)$ primes in this interval divide $A$ itself. Otherwise $a_\ell\mid4N$, so a large such divisor restricts $\ell$ to one of at most two classes modulo a number $>G/4$, costing $O(Y/G+1)$ integers per divisor. Denote the remaining set by $\mathcal L$ and its size by $K$. It contains at least half the primes in the interval.

The function $k\mapsto f_\ell(B+Ak)$ has period $D_\ell=L_\ell/a_\ell$. For two primes of $\mathcal L$ write $e=\gcd(D_\ell,D_{\ell'})$. When $e\le G$, the average of their product over a complete common period is $O(m^4Y^{-\delta})$. Indeed, conditional on $k\bmod e$, the two residues modulo their periods are independent by CRT. On either side $B+Ak$ is then uniform in one residue class modulo $a_\ell e$ inside the original period. Indeed $\gcd(A/a_\ell,D_\ell)=1$ and $e\mid D_\ell$, so $\gcd(Ae,L_\ell)=a_\ell e$. Since $a_\ell e\le G^2<\ell$, (3) bounds each mean by $O(m^2Y^{-\delta/2})$.

There are $O(Y^2/G+Y\log Y)$ ordered pairs with $e>G$. Include the diagonal, and allow $O(Y)$ more pairs for a cross-divisibility $\ell\mid \ell'\pm1$ or the reverse. Otherwise the gcd of the original periods is $4\gcd(N,N')$. Sum $O((Y/j+1)^2)$ over $G/4<j\le 3Y$, allowing either sign for each neighbor.

Passing from a full joint period to $X$ consecutive terms costs $O(Y^4/X)$ per normalized correlation since both periods are $O(Y^2)$. Thus
$$
 \frac1X\sum_{k=1}^X
 \left(\frac1K\sum_{\ell\in\mathcal L} f_\ell(B+Ak)\right)^2
 \ll m^4Y^{-\delta}+\frac{\log^2 Y}{G}
       +\frac{\log^3 Y}{Y}+\frac{Y^4}{X}
 \ll Y^{-\delta/5}.
$$
No primality condition is imposed in this average. For a prime $q>3Y$ where fewer than one eighth of all primes in the interval detect a nonsquare, fewer than one quarter of $\mathcal L$ do, hence the absolute inner mean is at least $1/2$. For each candidate this costs $O(XY^{-\delta/5})$ positions. This argument uses a second moment, with no independence assumption between different sequences or multipliers. [simultaneousMoment](MovingMoment.lean) and [windowBound](WindowWitness.lean) give the deterministic sum-of-correlations inequality in the all-tests-missed case.

Take $c=\delta/240$. For large $X$ we have $X^c\le Y^{\delta/30}$. The smaller box requires at most $O(Y^{3\delta/30})$ choices of pair and multiplier, the other statement at most $O(Y^{\delta/30})$. Sum the four bounds, include the $O(Y)$ small prime inputs and use (1). This proves §1.

## 6. A single new prime can test several multipliers at once

Here is a second way to enter a surviving progression. Fix one admissible pair, any reduced progression $q\equiv B\bmod A$, and any finite nonempty set $\mathcal M$ of distinct positive multipliers. There are arbitrarily large auxiliary primes $\ell\equiv1\bmod4$ such that a fraction
$$
                         2^{-1-|\mathcal M|}+o(1)
$$
of the reduced classes extending the progression modulo $\operatorname{lcm}(A,4\ell N)$ have $q$ square modulo $\ell$ and **every** $F_m(q)$ a nonsquare there. The error tends to zero along the indicated auxiliary primes. For prime inputs above $3\ell$ these classes certify all the requested indices at once. The tests are compatible with $B=1$ and $A$ containing every modulus of a previously chosen fixed list.

Indeed by §3 and the prime number theorem modulo four we can take arbitrarily large such $\ell$ satisfying (2) and missing $A$. For each nonempty subset of $\mathcal M$ repeat §4 with the product of the corresponding words. The largest multiplier supplies a simple root since its top index occurs just once. The degree cost is bounded in terms of $\mathcal M$. Thus the mean of the product of the corresponding symbols on odd classes modulo any $g\mid4N$ is $O_{\mathcal M}(gY^{-\delta})$ when parity is fixed. With odd $g$ use the bound for the mean with zero on even inputs. When $g\ge\ell$, the trivial bound one suffices since $gY^{-\delta}\ge1$.

To restrict to units modulo $4N$, put $g_0=\gcd(A,4N)$. Start with the class modulo $g_0$ and impose coprimality by inclusion-exclusion over $j\mid4N$. Each compatible intersection has modulus $g=\operatorname{lcm}(j,g_0)$, so its relative weight $g_0/g$ cancels the growth in the mean bound. After normalizing for the units the error is at most
$$
 O_{A,\mathcal M}\big(Y^{-\delta}\tau(4N)\,4N/\varphi(4N)\big)=o(1).
$$
All the factors are nonzero on units because $d\mid N$ and $d>\max\mathcal M$. Expanding the product of indicators $(1-\chi(F_m(q)))/2$ gives the asserted independent signs. The square condition on $q$ contributes an independent half by CRT at $\ell$. As $-1$ is square, a single prime now rejects all four choices in (1). Prime equidistribution in fixed progressions gives the same relative density after $\ell$ is chosen.

This proof supplies a terminating search for a new test in every fixed reduced progression. It does **not** give a terminating cover of every input. A finite list always permits a new progression as in §2. Also, distinctness of multipliers in this last argument is for one sequence. A joint independence assertion for several sequences would require an additional check on common roots.

### How fast can a finite list reduce the survivors?

For one fixed sequence and multiplier the test at one fresh prime can certify close to a quarter of the inputs in any previously fixed reduced class. Allowing two different detecting primes improves the rate. In fact, fix **any finite list of $J$ triples** $(P,Q,m)$ as in §1, a fixed reduced progression, an integer $r\ge1$ and $\epsilon>0$. There are $r$ auxiliary primes, all $1\bmod4$, such that for **each triple** the relative density among prime inputs left uncertified by (1) using just those primes differs from
$$
                           2^{1-r}-4^{-r}
$$
by at most $\epsilon$. The relative density left uncertified for at least one triple is thus at most $J(2^{1-r}-4^{-r}+\epsilon)$. For example, ten well-chosen tests leave under one prime input in 500 for each triple if the error is small enough. This gives no upper bound on how large the tests need to be.

To prove this, refine the starting progression by all earlier periods and restrict to reduced classes. Only finitely many classes occur at a given step. Choose a single new prime large enough for the preceding argument for each triple separately in every such class. This is possible because the shifted-prime loss is common to all pairs, the other discards in §3 have density zero for each fixed pair and the finite set of old periods is fixed before making this choice. For each triple the signs of $F_m(q)$ and $qF_m(q)$ then have the four joint probabilities $1/4+o(1)$, uniformly on those classes. Indeed the sign of $q$ is an independent fair sign. All previous outcomes for that triple are constant within each class. Conditional on any previous history, the chance the first sign is positive is therefore within $\eta$ of $1/2$, and likewise for the second sign. The chance both are positive is within $\eta$ of $1/4$. Choose $\eta<\epsilon/(3r)$. Multiplication over the steps changes each of the three ideal probabilities by at most $r\eta$, by telescoping. Since $-1$ is square, missing a certificate means the first sign stayed positive throughout or the second did. Inclusion-exclusion proves the formula. Finitely many prime inputs dividing the periods or below the threshold have no effect on densities. No independence between triples is needed.

There is a different guarantee if we want small tests in a finite interval. In §1 **one list of $O(\log X)$ primes** from $[Y,2Y)$ suffices for all the claimed certificates outside the same exceptional set. Take all the requirements consisting of a good prime input, a triple and one candidate. There are $O(X^{1+3c})$ requirements. Each is met by at least an eighth of the available tests. By double counting some test meets at least an eighth of the remaining requirements at each step. After $r$ steps the count is at most the original count times $(7/8)^r$. This proves existence, without an efficiency claim for finding the list.

## 7. Audit and the actual gap

[Run log](audit-window.txt) · [Lean reports](window-checks.txt) · [Kernel replay](window-kernel.txt) · [Rebuild](check-window.sh)

For $P=1,Q=8,m=7$, $U_7=-167$. Set
$$
 A=\operatorname{lcm}_{\ell\le167,\ \ell\ \mathrm{prime}}\ \ell(\ell^2-1),
 \qquad q=1+27A .
$$
The audit proves this 73-digit number prime by Lucas's primality criterion using the full factorization of $q-1$. It has $q\equiv1\bmod14$ and $q\equiv1\bmod167$. All tests of $F_7(q)$ at primes through 167 give residue one. At $\ell=241$ the recurrence gives $F_7(q)\equiv124$, a nonsquare, while $q\equiv217$ is a square and so is $-1$. Thus the same prime rules out all four candidates. The audit also checks all four candidates for 128 multipliers and eight sequences at this $q$, including both root types. It independently checks (4) in 42,720 cases using a quadratic algebra, including the exact square scalar in the period shift. These are checks of the reduction, not evidence for an empty exceptional set.

The Lean results cover the four-candidate implication, bounded-prime obstruction, local substitution, simple zero under the stated order hypothesis, and finite second-moment reduction. The supply of auxiliary primes, Weil estimates, asymptotic counts and sign-pattern argument are **paper proofs**. The unconditional claim here is about the mathematical inputs used, not a claim of end-to-end formal verification.

For a universal contradiction one still has to rule out an individual prime whose symbols align at all tested places. Averages allow such primes, however small the exceptional proportion. The best next target is a deterministic obstruction to that alignment which can use the actual coefficient and index data without freezing the set of places. The argument also leaves indices without a prime factor large relative to the remaining multiplier outside its quantitative regime.

## 8. Parallel approaches and reproduction

* The [returning-prime proof](cross-return.md) handles all powers of the returning prime under either of two residue conditions. Lean verifies the general criterion for all powers given the rank law and coverage hypotheses, and the new coverage argument at 11.
* The [four-conjugate argument](quartet-infinity.md) targets $4\mid Q$ and indices supported on 2 and one odd prime, under two explicit conditions on that prime. The audit restored two terms in the depth-two identities. Both signs vanish, as required in the revised [Lean check](QuartetInfinity.lean).
* The [height argument](centered-gap.md) excludes squares near four specific coefficient ratios. Its quantitative conditions still depend on the index.

Run the [neighbor build](neighbor-axis.md#verification) first, retaining its output directory as **neighbors**. The symbolic identity check uses SymPy. The first four audit outputs are combined in [one log](audit-window.txt), with the [field calculation](audit-infinity.txt) separate.

~~~sh
sh check-window.sh "$out" "$lucas" "$effective" "$construction" "$above" "$squarefree" "$neighbors"
python3 -B audit-window.py
python3 -B audit-quartet-identities.py
python3 -B audit-cross-return.py
python3 -B audit-centered-gap.py
python3 -B audit-infinity.py
~~~
