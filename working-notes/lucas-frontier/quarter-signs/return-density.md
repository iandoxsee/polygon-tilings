# How often a local test rules out a return

Fix $e\in\{-1,1\}$. A **candidate** is a pair $(q,H)$ with $q$ prime, $H$ a positive squarefree divisor of $q-e$ with an odd prime factor, and $Hq>30$. Set $k=(q-e)/H$. We count pairs, giving each pair weight one, regardless of how many sequences realize it.

Call this pair **certified** if there exists a prime $\ell\equiv1\pmod4$ with $q>\ell+1$ such that

* $q$ is a quadratic nonresidue modulo $\ell$,
* $H$ has prime factors $p_-,p_+$ with $p_-\equiv1\pmod{\ell-1}$ and $p_+\equiv1\pmod{\ell+1}$, possibly the same factor.

The [local argument](neighbor-axis.md) implies that for a certified pair **every admissible sequence in which $q$ first divides at $H$ has an odd-multiplicity primitive witness at $Hq$**. The correction at such a return is $q$. Pairing forces the uncorrected product to be a nonzero square modulo $\ell$, while both signs of the correction are nonsquares. The test above uses just the $+1$ residue for each factor.

**Example.** Take $H=91$, $q=547=6H+1$ and $\ell=5$. The factors $13$ and $7$ are respectively one modulo four and six, though neither is one modulo 24. The prime $547$ is two modulo five. This certifies index $49777$ for all admissible sequences of rank $91$ at $547$. For instance $(P,Q)=(11,1104)$ has negative discriminant and $8\mid Q$. It is admissible since the coefficients are coprime and $P^2/Q$ is nonintegral, excluding a root-of-unity ratio. The roots reduce to $1$ and $10$. Modulo $547$ the powers $10^{91},10^{13},10^7$ are $1,544,293$, so the order is exactly $91$.

## Claims

1. Among **all candidates** with $q\le x$, the fraction certified tends to one.
2. The fraction also tends to one for each fixed $k$, counting only candidates with $q=kH+e$.
3. Uniformly for $1\le k\le(\log x)^A$, for any fixed $A>0$, the uncertified fraction is
$$
 \ll_A \frac{(\log M)^3\log\log M}{M},\qquad M=\log\log x
$$
as $x\to\infty$.

These are claims about coverage of a finite test on integers. The [effective tail](effective-granville.md) by itself says nothing about how often this particular test succeeds. All three proofs below are paper arguments. None covers every candidate. They also leave the case of no prime correction open.

We use $\pi(x;m,a)$ for the number of primes at most $x$ congruent to $a$ modulo $m$, and $\operatorname{Li}(x)$ for the logarithmic integral. We use the standard Brun–Titchmarsh bound $2x/(\varphi(m)\log(x/m))$ for reduced classes with $x>m$, and Bombieri–Vinogradov in the form
$$
 \sum_{m\le x^{1/2-\eta}}\max_{(a,m)=1}
 \left|\pi(x;m,a)-\frac{\operatorname{Li}(x)}{\varphi(m)}\right|
 \ll_{B,\eta} \frac{x}{(\log x)^B}
$$
for every fixed $B>0$ and $0<\eta<1/2$. The individual asymptotic for polylogarithmic moduli with an arbitrary log saving is Siegel–Walfisz.

### Allowing repetitions

The same three conclusions hold if $H$ is allowed to be **any** divisor with an odd prime factor, including one with repeated prime factors. A certificate then gives witnesses at $Hq^a$ for every $a\ge1$, by [neighborPowers](NeighborPowers.lean). Indeed the two required factors still divide the radical, and the certified pair has $q\ge7$ and $\operatorname{rad}(H)q>12$. In the estimates below the upper bounds for uncertified pairs are already taken without the squarefree restriction. The squarefree lower bounds suffice for the enlarged denominator as well.

## 1. A finite collection of tests

Given $\epsilon>0$, choose $L$ with $2^{-L}<\epsilon$ and distinct primes $\ell_i\equiv1\pmod4$ with $\sum_i1/(\ell_i-1)<\epsilon$. For each $i$ take a finite set $\mathcal P_i$ of primes $p\equiv1\pmod{\ell_i^2-1}$, all larger than every $\ell_j$, such that
$$
 \sum_i\prod_{p\in\mathcal P_i}(1-1/p)<\epsilon.
$$
This uses divergence of the sum of reciprocals of primes in a reduced progression, for instance by partial summation of the prime number theorem in progressions. We may also avoid any prescribed finite set of primes. A single $p$ from the list supplies both required factors. We may discard bounded $q\le1+\max_i \ell_i$ at a cost depending only on the tests.

For $k$ coprime to all $\ell_i$, the following two events together account for at most $2\epsilon$ of the reduced residue classes above $q\equiv e\pmod k$, measured at a common multiple of all the test moduli.

* Some $\mathcal P_i$ has no factor of $H=(q-e)/k$. Indeed, for distinct $p$ the conditions $p\mid H$ are independent by the Chinese remainder theorem. For a subset with product $d$, the fraction is $\varphi(k)/\varphi(kd)$, the product of $1/p$ for $p\mid k$ and $1/(p-1)$ otherwise.
* $q$ is a square modulo every $\ell_i$. The fraction is exactly $2^{-L}$.

The two events are combined by a union bound. Outside them the pair passes the test whenever it is a candidate. By inclusion-exclusion the first event can be counted using only progressions of modulus $kd$ with $d$ from a fixed finite set. The second uses $k\prod_i\ell_i$. Primes equal to auxiliary primes contribute a bounded error.

## 2. Counting all candidates

We will use
$$
 S(y)=\sum_{j\le y}\frac1{\varphi(j)}=C_0\log y+O(1),\qquad
 C_0=\sum_{d\ge1}\frac{\mu^2(d)}{d\varphi(d)}.
$$
Expand $1/\varphi(j)=j^{-1}\sum_{d\mid j}\mu^2(d)/\varphi(d)$ and use the harmonic sum. The series for $C_0$ converges even with an extra $\log(2d)$ by $\varphi(d)\gg\sqrt d$.

There are $\gg x$ candidates. Restrict to squarefree $3\le H\le x^{1/3}$ and count $q\equiv e\pmod H$ by Bombieri–Vinogradov. The main term suffices since
$\sum_{H\le y}\mu^2(H)/\varphi(H)\ge\sum_{H\le y}\mu^2(H)/H\gg\log y$
by the positive density of squarefree integers. The condition $Hq>30$ removes only boundedly many pairs.

For an upper bound on uncertified pairs we can drop squarefreeness. Fix $0<\delta<1/8$ and put $D=x^{1/2-\delta}$.

**Small multipliers, $k\le D$.** Multipliers divisible by some $\ell_i$ have total weight $\sum 1/\varphi(k)\le\epsilon S(D)$ since $\varphi(\ell_i j)\ge(\ell_i-1)\varphi(j)$. For the others use §1. Bombieri–Vinogradov applies after summing over $k$ because the extra factors in the moduli are fixed, so $kd\le x^{1/2-\delta/2}$ for large $x$. For each fixed $d$ the map $k\mapsto kd$ is injective. Thus this range contributes $O(\epsilon x)+o(x)$.

**Small ranks, $H\le D$.** Again discard multiples of any $\ell_i$ at weight at most $\epsilon S(D)$. For one fixed list with product $b$, the weight of ranks missing that list is at most
$$
 \sum_{d\le D}\frac{\mu^2(d)}{d\varphi(d)}
 \sum_{m\le D,\ (m,b)=1}\frac1m
 \le C_0\prod_{p\mid b}(1-1/p)\log D + O_b(1)
$$
by the same divisor expansion and finite inclusion-exclusion. The combined discarded weight is $O(\epsilon\log x)+O_{\epsilon}(1)$ with the lists fixed in terms of $\epsilon$. For all remaining $H$, uncertified candidates require $q$ square modulo every $\ell_i$, a fraction $2^{-L}$ of reduced classes above $q\equiv e\pmod H$. Sum the counts over $H$ by Bombieri–Vinogradov just as for $k$. The contribution is $O(\epsilon x)+o(x)$.

**Both factors large.** Here $D<H\le(x+1)/D$. Brun–Titchmarsh gives an upper bound
$$
 \ll \frac{x}{\log x}\big(S((x+1)/D)-S(D)\big)\ll \delta x+x/\log x.
$$
Overcounting the first two ranges is harmless. First let $x\to\infty$, then take $\epsilon,\delta$ arbitrarily small. This proves claim 1.

## 3. Fixing the multiplier

We need a lower bound for the denominator. Uniformly for $k\le(\log x)^A$, among primes $q\le x$ in the progression $q\equiv e\pmod k$, the proportion with squarefree $H$ is bounded away from zero. To see this first forbid $r^2\mid H$ for primes $r\le R$ with $R$ fixed. By Siegel–Walfisz and inclusion-exclusion the surviving proportion is
$$
 \prod_{r\le R}\left(1-\frac{\varphi(k)}{\varphi(kr^2)}\right)+o(1)
 \ \ge\ \prod_{r\ \mathrm{prime}}\left(1-\frac1{r(r-1)}\right)+o(1).
$$
The infinite product is positive. For $R<r\le x^{1/4}$ use Brun–Titchmarsh at modulus $kr^2$, costing a proportion $\ll\sum_{r>R}1/(r(r-1))$. For larger $r$ count multiples of $r^2$ through $(x+1)/k$, at most $O(x^{3/4}/k)$ in total. Take $R$ large. Excluding $H=1,2$ and bounded $Hq$ does not affect the lower bound.

For a fixed $k$ choose the tests in §1 away from $k$. The ordinary prime number theorem in fixed progressions gives an uncertified fraction at most $2\epsilon+o(1)$ relative to the whole progression. Divide by the positive lower bound and let $\epsilon$ tend to zero. This proves claim 2 with only fixed-modulus prime number theorems and Brun–Titchmarsh.

## 4. Uniformity for polylogarithmic multipliers

Here $k$ could contain all primes in any fixed collection. We allow the auxiliary primes to grow and use **different factors** for the two congruences in the test.

Fix $A>0$, take $C=10(A+1)$ and $M=\log\log x$. Take all primes $\ell_i\equiv1\pmod4$ in $[CM,2CM]$ not dividing $k$. Their number $L$ is $\gg_A M/\log M$ by the prime number theorem modulo four, since $\log k\le AM$ and each excluded prime costs at least $\log(CM)$. Write $m_{i,-}=\ell_i-1$, $m_{i,+}=\ell_i+1$.

### Lists of primes

For each modulus $m=m_{i,\pm}$ take primes
$$
 \exp(\sqrt{\log x})\le p\le x^{0.09},\qquad p\equiv1\pmod m.
$$
All are larger than $k$ and every $\ell_i$ for sufficiently large $x$. With weight $w_p=1/(p-1)$ their sum is
$$
 \frac{M/2+\log(0.09)}{\varphi(m)}+O_A(M^{-10}).
$$
The same formula holds when $m$ is the least common multiple of two listed moduli. Indeed all these moduli are $O_A(M^2)$, so partial summation of Siegel–Walfisz over the indicated interval gives this error uniformly. Replacing $1/p$ by $1/(p-1)$ costs $O(\exp(-\sqrt{\log x}))$.

For each individual modulus the sum exceeds $\lambda=1/(10C)$ for large $x$. Stop at the first prime bringing the weight to at least $\lambda$. This gives a finite list $\mathcal L_{i,\pm}$ of weight $\lambda+O(\exp(-\sqrt{\log x}))$.

For any two distinct lists with moduli $m,m'$, the weight of their intersection is
$$
 \ll_A \frac{\gcd(m,m')\log\log M}{M}.
$$
Use the formula at the least common multiple and $u/\varphi(u)\ll\log\log(3u)$. The two moduli for one $i$ have gcd two. All listed moduli are distinct because the $\ell_i$ are one modulo four. The total intersection weight summed over pairs of distinct lists is
$$
 \ll_A M\log M\log\log M,
$$
since $\sum_{a,b\le y}\gcd(a,b)\ll y^2\log y$ by expanding $\gcd(a,b)=\sum_{d\mid a,\ d\mid b}\varphi(d)$.

### Two moments over primes

Take $q$ uniformly among primes $q\le x$ with $q\equiv e\pmod k$, without imposing squarefreeness on $H=(q-e)/k$. Write $B_i$ for the indicator that $q$ is a nonsquare unit modulo $\ell_i$, and $I_p$ for the indicator of $p\mid H$. Define
$$
 Z_{i,\pm}=\sum_{p\in\mathcal L_{i,\pm}} I_p,\qquad
 T=\sum_i B_i Z_{i,-} Z_{i,+}.
$$
If $T>0$ and $(q,H)$ is a candidate, it is certified. Indeed a list factor gives $q\ge p-1>\ell_i+1$ for large $x$.

For the first two moments of $T$ we may calculate in the following independent model up to additive $o(1)$ in **each full moment**. Give each $B_i$ probability $1/2$ and each $I_p$ probability $w_p$. Take independent indicators for distinct primes, retaining a single indicator whenever a prime appears repeatedly.

To justify this, expand the moments into ordered tuples. Each contains one or two distinct $\ell_i$ and at most four distinct list primes $p$. The modulus
$$
 k\prod_{i\ \mathrm{used}}\ell_i\prod_{p\ \mathrm{used}}p
$$
is at most $x^{0.37}$ for large $x$. At each list prime the imposed residue is $e$, a unit. The Chinese remainder theorem gives the independent model main term multiplied by $\operatorname{Li}(x)/\varphi(k)$. There are $O_A(M^2)$ reduced classes per tuple. For fixed indices $i,j$ and modulus, unique factorization recovers the set of list primes, leaving at most $4^4$ ordered assignments, including repetitions. Therefore the total error before normalization is
$$
 \ll_{A,B} L^2 M^2 x/(\log x)^B
$$
by Bombieri–Vinogradov. Take $B>A+5$. The denominator is asymptotic to $\operatorname{Li}(x)/\varphi(k)$ by Siegel–Walfisz with arbitrary log saving, so its relative error times a model moment of size $O_A(L^2)$ is $o(1)$ as well.

In the model $\mathbb E T\ge L\lambda^2/2$, because repeated prime indicators only increase the product expectation. The diagonal terms in $\operatorname{Var}(T)$ cost $O_A(L)$. Indeed for each $i$ the sum $Z_{i,-}+Z_{i,+}$ is at most twice a sum of independent indicators of bounded total mean, so its fourth moment is bounded by expanding into tuples with one through four distinct primes.

For $i\ne j$ all tuples sharing no list prime across the two terms contribute zero covariance. For the rest bound covariance by the joint expectation. Group the four slots by equality of primes. A block meeting both $i$ and $j$ contributes at most the intersection weight for a pair of their lists. Each remaining block contributes at most the weight of a single list, bounded independently of $x$. There are only finitely many partitions of four slots, and dropping distinctness between blocks gives an upper bound on the resulting sum of products of weights. Thus the total cross contribution is at most a constant times the total intersection bound above.

Returning to actual primes, the additive moment errors change the variance by $o(L)$ because the first moment is $O_A(L)$. Chebyshev's inequality gives
$$
 \Pr(T=0)\ll_A\frac{L+M\log M\log\log M}{L^2}
 \ll_A\frac{(\log M)^3\log\log M}{M}.
$$
Divide by the uniform lower bound in §3. This proves claim 3. Because the estimate uses Siegel–Walfisz, this proof supplies no numerical threshold for when the test covers a specified fraction.
