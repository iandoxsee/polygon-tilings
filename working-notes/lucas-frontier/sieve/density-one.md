# Almost all indices for a fixed sequence with complex roots

**Proposed proof for adversarial review.** Keep the setting of the [prime sieve](prime-sieve.md). Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion characteristic-root ratio. Then we propose that **all but $o(X)$ indices up to $X$** have a prime outside $P^2-4Q$ making its first appearance with odd exponent in $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. This allows an infinite exceptional set and provides no universal threshold. All limits are for one fixed sequence.

**Scope relative to earlier work here.** The [Lucas and Lehmer draft](../../../dominoes/lucas-density.md) already proposes a stronger density conclusion, simultaneous in many parameters, by a different route. The interest of this proof is the independent reduction to signs, including an interval theorem with no recurrence in its hypotheses. Neither draft is externally verified.

A quantitative estimate and an interval version appear in §6. The new idea is to let the odd cofactor be arbitrarily large relative to the largest prime, and to vary the **two-part of the test prime minus one**. In characteristic two, each prime in the cofactor increases the order of vanishing of a polynomial by a predictable amount. Usually the polynomial survives and has many nonzero coefficients. These give forbidden residues for a sieve. The proof averages over cofactors. It does not give a good estimate at every individual cofactor.

## 1. Largest prime and test primes

Fix $a=v_2(n)$ and a small constant $0<\epsilon<1/4$. Write $n=2^a Dp$ with $D$ odd and $p$ the largest prime divisor. Up to $O(\epsilon X)+o(X)$ indices, we can suppose
$$
 X^\epsilon<p\le X^{1-\epsilon},\qquad 2^aD\ge X^\epsilon,\qquad p\nmid D,\qquad 2^aD\nmid p\pm1
$$
where the last condition excludes both signs. Indeed the logarithm of the part supported on primes up to $X^\epsilon$, summed over all integers up to $X$, is at most $X\sum_{q\le X^\epsilon}(\log q)/(q-1)\le X(\epsilon\log X+O(1))$, summing over primes. Discard integers up to $\sqrt X$ and use Markov. The upper tail costs $O(\epsilon X)+o(X)$ by the reciprocal sum of primes. Repeated large primes cost $o(X)$ by summing $X/p^2$, and the last exclusions cost $o(X)$ by the divisor bound summed over $p\le X^{1-\epsilon}$.

The lower bound on $2^a D$ is a separate discard. There are at most $X^\epsilon\pi(X^{1-\epsilon})\ll X/\log X$ pairs below this bound after imposing the upper cutoff on $p$, even across all layers.

At a failure every valuation of the element $B$ in §1 of the prime sieve is even. In that proof replace the fixed-cofactor exclusion by the following. An old prime $l\mid 2^a D$ would require $p\mid l\pm1$, impossible for a smaller prime and $p>3$. An old $p$ would require $2^aD\mid p\pm1$, already excluded. Thus equations (1)–(4) of that note apply. For clarity below $B$ will instead denote a power of two.

Set $L=\log\log X$, and take $B=2^b$ the smallest power of two at least $L^{1.02}$. Take all complete dyadic ranges $(R,2R]$ in
$$
 [\exp((\log X)^{1/4}),\ \exp((\log X)^{1/2})].
$$
The test set $\mathcal R_R$ consists of primes in this range with
$$
 r\equiv 1+3B\pmod{6B},\qquad
 \lfloor\eta r\rfloor+\rho\equiv1\pmod2.
$$
Here $\eta$ is the irrational angle and $\rho$ the indicator of the Jacobi correction in the prime sieve. Thus $r\equiv1\pmod{12}$ and $v_2(r-1)=b$. Uniformly,
$$
 |\mathcal R_R|\asymp R/(B\log R),\qquad
 \sum_{R}\sum_{r\in\mathcal R_R}1/r\asymp L/B.                 \tag{5}
$$
Indeed $\varphi(6B)=2B$, and Siegel–Walfisz applies since $B\ll (\log\log R)^{1.02}$. The parity cuts this asymptotic in half. To see it, use exactly the finite-type bound and exponential sum argument of [the uniform note, §2](uniform.md) at frequencies $h\eta/2+k/(6B)$ for $1\le h\le(\log R)^2$. A reduced approximation with $q\le\sqrt R$ and error at most $2/(q\sqrt R)$ has $\|3Bhq\eta\|\le12B/\sqrt R$, so $q\ge R^{c}$ for a fixed $c>0$. Vaughan's bound gives a power saving, uniform in $k$ and $h$. Orthogonality and Erdős–Turán give the claim.

## 2. From opposite signs to many excluded classes

At fixed $D$ omit tests dividing $D$. In (3) of the prime sieve only one class bit depending on $p$ is needed since rational endpoint floors at $r$ are even. It is $\tau=\sum_{t\in\mathcal T}\lfloor\eta tp\rfloor\bmod2$, $\mathcal T=\{D/e:e\mid\operatorname{rad}(D)\}$. Fix it. On the nonzero residues modulo $r$ let
$$
 H_r(x)=F_r(x)+\rho\,\operatorname{bit}\left(\frac{2^x-1}{2^r-1}\right).
$$
Here $F_r$ uses the odd lift as in (2), the Jacobi symbol uses any positive lift and the bit takes $+1,-1$ to $0,1$. The residue is nonzero so the symbol is defined. By (3)–(4) a necessary condition on $p$ is
$$
 \sum_{t\in\mathcal T}H_r(tp)=\text{constant depending only on }D,r,\tau .      \tag{6}
$$
Indeed $\Phi_D(2^p)=\prod_{e\mid\operatorname{rad}(D)}(2^{pD/e}-1)^{\mu(e)}$ and each factor is invertible modulo $2^r-1$ as $r\nmid Dp$. By the opposite-class calculation of §3 of the prime sieve, $H_r(-x)+H_r(x)=1$.

Choose a primitive root $g$ modulo $r$. Represent the values of $H_r$ by $A(T)=\sum_{i=0}^{r-2}H_r(g^i)T^i$ over $\mathbb F_2$ modulo $T^{r-1}-1$. The multiplicity of $T=1$ in the modulus is $B$. Since $(1+T^{(r-1)/2})A$ equals the all-ones polynomial, whose multiplicity is $B-1$, the multiplicity in $A$ is exactly $B/2-1$.

For each prime $l\ne r$ set
$$
 w_r(l)=\gcd(B,\log_g l),\qquad S_r(D)=\sum_{l\mid D,\ l\text{ prime}}w_r(l).
$$
Here $\log_g$ means exponent in the cyclic group. Equivalently $w_r(l)$ is the largest divisor of $B$ for which $l$ is that power modulo $r$. Set $w_r(r)=1$ for averaging only. The left side of (6) is a translate of $A$ acted on by one factor $1+T^{\log_g l}$ for every prime dividing $D$, by expanding the subsets. Each factor has multiplicity $w_r(l)$ truncated at $B$. If $S_r(D)<B/2$, the residual of (6), including the constant, therefore has exact multiplicity
$$
 V=B/2-1+S_r(D)<B-1.
$$
It excludes at least $2^{s_2(V)}$ nonzero classes modulo $r$, where $s_2$ counts ones in binary. Indeed reducing modulo $T^B-1$ cannot increase Hamming weight and preserves the multiplicity. For a polynomial of degree below $B$ write $A_0+T^{B/2}A_1$ in two halves. If $V<B/2$, the sum of halves has that multiplicity and weight at most the original. Otherwise the halves are identical and the weight doubles from multiplicity $V-B/2$ at the smaller length. Induction gives the bound.

For instance, take $P=1,Q=2,a=0,r=193$, so $B=64$, $g=5$ and $\lfloor\eta r\rfloor=74$. This test includes the Jacobi correction. The last two columns count the zeros and ones on the left side of (6). Whichever bit is required, at least the smaller count is excluded. The theoretical bound is deliberately conservative.

| Odd cofactor $D$ | $S$ | $V$ | Guaranteed exclusions | Zeros | Ones |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 31 | 32 | 96 | 96 |
| 5 | 1 | 32 | 2 | 90 | 102 |
| 7 | 8 | 39 | 16 | 104 | 88 |
| 35 | 9 | 40 | 4 | 80 | 112 |
| 105 | 13 | 44 | 8 | 96 | 96 |
| 1155 | 14 | 45 | 16 | 92 | 100 |
| 15015 | 15 | 46 | 16 | 100 | 92 |

## 3. Average size of the multiplicity increments

For each range we prove, writing $\mathbb E_r$ for uniform average over $\mathcal R_R$,
$$
 \mathbb E_r\sum_{l\le X,\ l\text{ odd prime}}\frac{w_r(l)}{l}\ll bL .       \tag{7}
$$
Expand $w_r(l)=1+\sum_{j=1}^b 2^{j-1}[l\text{ a }2^j\text{th power in }\mathbb F_r^\times]$. For $d=2^j$ it suffices to bound the average reciprocal-prime sum on the indicated set by $O(L/d)$.

**Small primes** $l\le(\log R)^{12}$. For odd $l$ the field $K=\mathbb Q(\zeta_B,l^{1/d})$ has degree $\varphi(B)d$ by Eisenstein at a prime over $l$, unramified in the cyclotomic field. It is Galois. All tests with $l$ a $d$th power split completely in it. The discriminant tower formula and the polynomial discriminant of $Z^d-l$ give
$$
 \log |\Delta_K|\ll [K:\mathbb Q]\log(Bl).
$$
Effective Chebotarev gives $\ll R/([K:\mathbb Q]\log R)$ completely split primes up to $2R$, uniformly here. In the Lagarias–Odlyzko estimate one may allow an exceptional-zero term bounded by the main term, and the condition $\log R\gg [K:\mathbb Q]\left(\log |\Delta_K|\right)^2$ holds with room to spare since degrees and log discriminants are only polynomial in $\log\log R$. The exponential error is negligible. By (5) this is a fraction $O(1/d)$. Sum over odd $l$ with weight $1/l$. The cofactor $D$ is odd throughout.

**Intermediate primes** $(\log R)^{12}<l\le R^4$. Use dyadic intervals $(Z,2Z]$, extending the last interval if necessary, with $Z\ge(\log R)^{12}$. Let $M$ be the number of primes there, $M\asymp Z/\log Z$. Set $k=\lceil 2\log R/\log Z\rceil$. For the sum $A(\chi)=\sum_{Z<l\le2Z}\chi(l)$ over primes, the multiplicative large sieve on the coefficients of its $k$th power gives
$$
 \sum_{r\in\mathcal R_R}\sum_{\chi\ne1\bmod r}|A(\chi)|^{2k}
 \ll ((2Z)^k+4R^2)k! M^k.
$$
All nonprincipal characters are primitive, and each ordered product occurs at most $k!$ times. After dividing by $M^{2k}$ the bound is $\ll(Ck\log Z)^k\ll R^{1/3}$, since $k\log Z\le6\log R$ and $k\le1+\log R/(6\log\log R)$. Hölder and (5) imply
$$
 \mathbb E_r\max_{\chi\ne1\bmod r}|A(\chi)|/M
 \le R^{-1/(4k)}\le Z^{-1/24}.
$$
By character orthogonality the average number of $d$th powers is at most $M(1/d+Z^{-1/24})\ll M/d$. The error is small uniformly since $d\le B$. Summing with weight $1/Z$ suffices.

**Large primes** $l>R^4$. Brun–Titchmarsh in each of $(r-1)/d$ residue classes gives $O(Z/(d\log Z))$ such primes in $(Z,2Z]$ for each test separately. Dyadic summation completes (7).

## 4. Binary weight for typical cofactors

Fix any $X^{\epsilon/2}\le H\le X$. For all but $o(H)$ odd $D\le H$, the tests with $r\nmid D$, $S_r(D)<B/2$ and $2^{s_2(V)}\ge L^{0.05}$ have total reciprocal weight $\gg L/B$. All little-oh bounds here are uniform in $H$.

First, the fraction of odd $D\le H$ with $S_r(D)\ge B/2$, averaged over each range, is $O(bL/B)=o(1)$ by (7), counting multiples of each odd prime trivially. Tests dividing $D$ cost $O(1/R)$ on average. There remain at most $L^{0.32}$ possible bad values of $S_r(D)$ for large $X$, since
$$
 \sum_{j\le0.05\log_2 L}\binom{b}{j}\le L^{0.32}.
$$
This follows from $\binom{b}{j}\le(eb/j)^j$ and $b=1.02\log_2 L+O(1)$.

Here is an elementary bound for concentration on any such set $E$, separately at each $r$. Apart from $o(H)$ integers, $D$ has a prime factor $l>H^\gamma$ where $\gamma=L^{-0.05}$. This follows by the small-prime logarithm estimate of §1. Put $u=D/l$. If $S_r(D)\in E$ then $S_r(u)$ lies in $E'$ of size at most $(b+2)|E|$, obtained by subtracting either zero or one of the powers of two up to $B$. For each $u$ the number of possible $l$ is $O(H/(u\gamma\log H))$ by the prime counting upper bound (when any candidate exists). We claim
$$
 \sum_{u\le H,\ S_r(u)\in E'}\frac1u\ll (\log H)|E'|/\sqrt L.
$$
Indeed extend to all integers supported on primes at most $H$, with weights $1/u$ of total mass $O(\log H)$ by Mertens. Under the resulting probability measure, indicators of prime divisibility are independent Bernoulli variables of means $1/q$ for primes $q\le H$. Generate each by activation with probability $2/q$ followed by a fair coin if activated. With probability $1-O(1/L)$ there are at least $L$ activated primes, by the reciprocal sum of primes and Chebyshev since $\log\log H=L+O_\epsilon(1)$. Conditional on the activated set, subsets giving any one value of $S_r$ form an antichain since all increments are strictly positive. Sperner's theorem bounds the probability of each value by $O(1/\sqrt L)$. This proves the claim. The resulting fraction $O(|E'|/(\gamma\sqrt L))$ is $o(1)$, as required.

Converting within-range averages to weights $1/r$ costs at most a factor of two. Sum over the ranges and use Markov with (5) to prove the assertion of this section.

## 5. Sieve and density

Fix one such good $D$, and set $Y=X/(2^a D)$. Only $Y\ge X^\epsilon$ is needed. Let $A$ be one class $\tau$ of remaining exceptional primes after removing $p\le Y^{1/3}$ and $T=|A|$. If $T>0$, then at each prime $s\le Y^{1/3}$ the set omits at least $\nu_s=1$ residue (zero), and at each good test $r$ it omits at least $\nu_r=1+\lceil L^{0.05}\rceil$. The tests are all at most $Y^{1/6}$ for sufficiently large $X$.

Apply the multiplicative form of the residue-class sieve in [§5 of the first sieve draft](prime-sieve.md) with product limit $Y^{1/3}$:
$$
 T\sum_{d\le Y^{1/3}}\mu^2(d)\prod_{s\mid d}\frac{\nu_s}{s-\nu_s}
 \ll Y.
$$
All products here are over primes. Each local factor is at least $1/s$ plus $L^{0.05}/s$ at good tests. Expand the product and retain just those terms choosing exactly one extra summand. This counts the marked factors separately even when the same $d$ has several test divisors. The sum is at least
$$
 L^{0.05}\sum_{r\ \mathrm{good}}\frac1r
 \sum_{w\le Y^{1/6},\ r\nmid w}\frac{\mu^2(w)}w
 \gg L^{0.05}\frac{L}{B}\log Y
 \gg L^{0.03}\log Y.
$$
The inner bound follows by the positive density of squarefree integers and removal of multiples of $r$. Hence the exceptional prime count for this $D$ is $o(Y/\log Y)$ uniformly, including the discarded small primes and both bits.

Sum over odd $D$ in dyadic blocks up to $X^{1-\epsilon}/2^a$, descending to $X^\epsilon/2^a$ by the separate cofactor discard. Bound the last partial block by the full block for the count of bad cofactors. Bad $D$ are $o(H)$ per block and receive the trivial prime count $O(Y/\log Y)$. Each block thus costs $o(X/\log X)$ for fixed $\epsilon,a$, and the total is $o(X)$. Now let $\epsilon$ decrease to zero. This proves zero upper density of failures on the layer $v_2(n)=a$. The layers $a\ge A$ cost at most $X/2^A$ indices, so the same conclusion holds without restriction.

As in [the square-product corollary](uniform.md), the rank of prime-exponent parities of the first $N$ absolute terms is then $N-o(N)$. Only $2^{o(N)}$ subsets have square product, including the empty one. This still does not settle finiteness of exceptional indices.

## 6. Two consequences and an explicit rate

**Variable endpoints.** The argument also applies to a purely combinatorial interval test. Fix one irrational $0<\eta<1/2$ of finite type, meaning $\|h\eta\|\gg h^{-\kappa}$ for positive integral $h$. Add any subset of the rational endpoints $1/6,1/3,1/2$ and call the resulting set $\Lambda$. Fix $\rho\in\{0,1\}$. For almost every odd integer $m$ there is a prime $r\equiv1\bmod12$ not dividing $m$ for which
$$
 (-1)^{\sum_{\lambda\in\Lambda}\sum_{1\le j<\lambda m,\ (j,m)=1}\lfloor rj/m\rfloor}
 \ne
 \left(\frac{2^r-1}{\Phi_m(2)}\right)^{\rho}.
$$
Indeed the assumed equality at all such primes is the sole input used after §1. Apply the proof at $a=0$, choosing $p$ the largest prime factor of $m$. The argument is unchanged by adding any fixed finite collection of rational cutoffs in $(0,1/2]$ provided the progression of test primes is also restricted to $1$ modulo twice each denominator. For sufficiently large $B$ this is compatible with the exact two-part of $r-1$ and costs only a constant factor in (5). Rational endpoints equal to a unit fraction $j/m$ are excluded once $m$ exceeds their denominators. Thus with $\rho=0$ this covers a single irrational arc or one with rational intervals added modulo two. It does not handle a purely rational set of cutoffs, because the opposite-class bit used in §2 could then vanish.

**Rate for the Lucas theorem.** The same estimates give, for $L=\log\log X$ sufficiently large, the upper bound
$$
 \#\{n\le X:n\text{ exceptional}\}
 \ll_{P,Q} X\,(\log L)^2/L^{0.02}.
$$
Here is the bookkeeping to avoid any uniformity assumption hidden in a limit. Discard all $n$ divisible by $2^A$, $A=\lceil\log_2 L\rceil$. Use $\epsilon=1/L$ in the initial exclusions once for the whole interval. The small-prime logarithm estimate and Mertens' estimate with error $O(1/\log x)$ cost $O(X/L)$. The separate small-cofactor discard still costs $O(X/\log X)$. Repeated large primes cost $O(X^{1-1/L})$. For the old-prime exclusions use $\sum_{h\le X^{1-1/L}+1}\sum_{d\mid h}1\ll X^{1-1/L}\log X$. There is no extra dyadic factor in this count since $n=p d$ with $d\mid p\pm1$.

For $a<A$, the angle satisfies $\|k\eta_a\|\gg L^{-\kappa} k^{-\kappa}$ by the last paragraph of §4 of [the uniform note](uniform.md). The loss of $L^\kappa$ in §1 leaves a uniform power saving since $L\asymp\log\log R$. Equation (7) is unchanged. For all blocks considered, $H\ge X^{1/(2L)}$, so $\log\log H\ge L-\log(2L)$ suffices in §4. The total fraction of bad cofactors in each block is
$$
 O(bL/B+L^{-0.05}+bL^{0.32+0.05-1/2})
 =O((\log L)L^{-0.02}).
$$
For each good cofactor §5 saves a factor $L^{0.03}$ over the trivial prime bound, uniformly since $Y\ge X^{1/L}$ and the upper test limit remains below $Y^{1/6}$. At fixed $a$, sum over dyadic cofactor blocks. The trivial prime count for a block with $H/2<D\le H$ is $O(X/(2^a\log(X/(2^aH))))$ with endpoints truncated to the allowed interval. The sum of the reciprocal logarithms is $O(\log L)$ by harmonic summation between scales $\log X/L$ and $\log X$. Sum $2^{-a}$ over the layers for the stated rate. This asymptotic saving is extremely slow.

## Inputs and limits of checking

The [exact verification script](check_density.py) and [output](density.txt) check all nonzero binary polynomials of length 16, the opposite-class law, valuation and weight bounds across actual sign tables and the Jacobi factorizations. Run the script beside the original check.py with Python 3.10 or later. The tests do not establish any of the analytic estimates.

The arithmetic input is precisely the sign calculation in §§1–2 of the prime sieve. The two applications of the large sieve have different roles, averaging prime character sums over test moduli and bounding survivors for each cofactor. Standard sources for the analytic estimates are Davenport, *Multiplicative Number Theory*, and Iwaniec and Kowalski, *Analytic Number Theory*. For the small-prime estimate see Lagarias and Odlyzko, *Effective versions of the Chebotarev density theorem*, in *Algebraic Number Fields* (1977), allowing the possible real-zero term. The proposed proof is written mathematics and requires external review. No novelty claim is intended.
