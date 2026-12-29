# A power saving for prime sets with every exponent allowed

**Proof draft for review.** Fix $A>0$. For each squarefree $R$ test **all** coprime nonzero integers $|P|,|Q|\le(\log R)^A$ whose characteristic roots have nontorsion ratio, and **all** $n$ with $\operatorname{rad}(n)=R$. Count $R$ once if any test fails. A test asks whether some prime outside $P^2-4Q$ first divides a term of the sequence $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$ at positive index $n$ and has odd valuation there. Real and complex roots are allowed.

**Fixed number of primes.** Write $k=\omega(R)$ and define
$$
 F_1=161/61,\qquad F_{j+1}=(111/11)F_j+1.
$$
For each fixed $k\ge1$ and $\epsilon>0$ the proposed number of failing $R\le X$ with $k$ primes is
$$
 O_{A,k,\epsilon}\left(X^{1-1/F_k+\epsilon}\right). \tag{1}
$$

| Prime set | All indices tested | Exponent $1-1/F_k$ before adding $\epsilon$ |
|---|---|---|
| One prime | $p^a$ | $100/161=0.621118\ldots$ |
| Two primes | $p^a q^b$ | $0.963811\ldots$ |
| Three primes | $p^a q^b r^c$ | $0.996426\ldots$ |

The primes in the second row satisfy $pq\le X$. The bound requires no comparison between $p$ and $q$. Even the first row permits infinitely many failing primes. The [earlier box estimate](power-box.md) gave exponent $0.7$ at one prime with its exponent prescribed.

![When one prime is small use the larger prime alone. Otherwise use both primes.](few-supports.svg)

**Growing number of primes.** For each $0<c<1/\log(111/11)=0.43259\ldots$ and $0<\delta<1-c\log(111/11)$ the proposed **reciprocal sum** satisfies
$$
 \sum_{\substack{R>X\ \mathrm{failing}\\\omega(R)\le c\log\log R}}\frac1R
 \ll_{A,c,\delta} \exp(-(\log X)^\delta). \tag{2}
$$
The [unrestricted support argument](all-supports.md) covers arbitrarily many primes in density. Its divisor-tail estimate controls a union of multiples and does not establish convergence of the reciprocal sum. Here we get convergence for a growing number of primes. For instance one may take $c=0.4$ and $\delta=0.07$.

For one large prime and a growing list of multipliers tested together, see the [moving-prime extension](moving-prime.md).

## 1. A common small part of the period

The new idea is to keep many auxiliary primes whose periods have **the same small factor**. Progressions modulo that factor reduce the remaining frequencies to fractions with distinct prime denominators. To use the one-dimensional large sieve in a box of any dimension, separate each score into differences of successive conditional expectations.


Work on $X<R\le 2X$ with $L=\log X$, $W=\log L$ and $k=O(W)$. By [the return count and uniform height estimate](all-supports.md#7-the-coefficients-may-vary-too) we may remove $O_A(X^{7/8} L^{O_A(1)})$ supports and assume that at failure $C_n=\Phi_n(\alpha,\beta)$ is a positive square and each exponent is $O_A(L)$. This cost suffices for $k\ge2$. For $k=1$ there are no returns for large $X$. The index prime would have order one, forcing it to divide the discriminant, which has size $L^{O_A(1)}$.

Write $R=Bp_1\cdots p_r$ where the $p_i$ are the large primes. Let $Y$ be a scale with $L^\nu\le\log Y\le 2L$ for some fixed $\nu>0$. Fix a small constant $0<\xi<0.01$ and suppose
$$
 B\le Y^{0.11-2\xi},\qquad p_i\in[U_i,2U_i),\qquad U=\min_i U_i>Y.
$$
Take one fixed parameter pair and exponent vector, including the exponents on $B$. We claim the fraction of the **integer** box occupied by failing prime tuples after removing returns is at most
$$
 \exp(O_{A,\nu,\xi}(W^2))
 \left(Y^{-0.61(1-\xi)}+\frac YU\right). \tag{3}
$$

Use [the split-prime construction](all-supports.md#7-the-coefficients-may-vary-too), choosing the protective prime $d\asymp W^2$ outside $2PQ\Delta B$ (only $O_A(W)$ excluded prime divisors). Use $Y^{1-\xi}\le Z\le Y$ for the dyadic upper endpoint and require $R_*>Z^{0.61}$ in $\ell-1=sR_*$. In the auxiliary-prime proof replace the Bombieri–Vinogradov cutoff $Z^{0.49}$ by $Z^{0.4999}$. There is room for all fixed log powers in that theorem, and the two principal fractions now sum to
$$
 0.4999+2\log(0.5001/0.39)<0.998.
$$
These are the same estimates on the interval $(Z/2,Z]$ as in [the original prime supply](../../../dominoes/lucas-density.md#2-uniform-supply-of-auxiliary-primes). The available weight is $\gg_\xi\log Y/d$. The loss $O_A((\log Y)/d^2+W)$ from splitting completely is still negligible. Hence some such interval has $\gg Z/(d\log Z)$ primes before thinning.

Group by dyadic ranges of $s$ and choose a range with $\gg Z/(d\log^2 Z)$ primes. By pigeonholing within this range there is a **single** $s<Z^{0.39}$ with
$$
 J\gg\frac Z{s d\log^2 Z}
$$
primes. Within this group the $R_*$ are automatically distinct.

For each test use the centered score $f$ of [§6 of the support proof](all-supports.md#6-counting-all-the-choices-at-once), zero on nonunits. At fixed unit residues modulo $s$ it has mean zero in the remaining coordinates modulo $R_*$. Every failing prime tuple has $f\le-2^{-r-3}$. Indeed the same character argument applies, including the reflection for $r=1$. The transformed cofactor has degree at most $B$, so the final degree bound there is now
$$
 Z^{0.39+(0.11-2\xi)/(1-\xi)+o(1)}<Z^{1/2-\xi}
$$
for large $X$. The multipliers and subgroup costs remain $\exp(O(W^4))=Z^{o(1)}$.


## 2. A one-dimensional estimate in every box

Fix the residues $b_i$ modulo $s$ and write $p_i=b_i+s u_i$ with $u_i$ in intervals of lengths $H_i\asymp U_i/s$. For the test belonging to a given $R_*$ regard its score as a function $f$ of $u$ modulo $R_*$. Each coordinate change is bijective modulo that prime. Let $f_i$ be its average over the last $r-i$ coordinates on the full residue grid. In particular $f_0=0$ and
$$
 f=\sum_{i=1}^r (f_i-f_{i-1}).
$$
For fixed earlier coordinates the $i$th difference is bounded by two and has mean zero as a function of $u_i\bmod R_*$. Fourier expansion in that variable therefore uses only frequencies $h/R_*$ with $1\le h<R_*$. The sum of squared Fourier coefficients for this test is at most four by Parseval.

For different tests all these frequencies are distinct, with separation at least $(s/Z)^2$ modulo one by the denominator bound. The dual additive large sieve (the separated-frequency inequality, e.g. Montgomery and Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134) gives
$$
 \sum_{u_i}\left|\sum_{\rm tests}(f_i-f_{i-1})\right|^2
 \ll (H_i+(Z/s)^2)J .
$$
An elementary estimate with a spare logarithm works as well. Expand the square and sum the exponentials by the geometric series. In each row of the resulting matrix the diagonal contributes $H_i$. The other absolute values sum to $O((Z/s)^2\log Z)$ by separation, summing reciprocal distances from that frequency around the circle. Use $2|ab|\le |a|^2+|b|^2$ on each pair and Parseval. This extra logarithm fits the overhead in (3).

The inner coefficients can depend on earlier coordinates, which are fixed during this application. Divide by $H_i$, average the other variables over their intervals, and apply Cauchy–Schwarz to the sum over $i$. The mean square of the total score is at most
$$
 O\left(r^2J\left(1+\frac{Z^2}{sU}\right)\right).
$$
On each remaining failing tuple the total has absolute value at least $2^{-r-3}J$. Hence the failing fraction in each residue box is
$$
 \ll r^2 4^r d\log^2 Z \left(\frac{s}{Z}+\frac ZU\right).
$$
Averaging over residue boxes proves (3). The shared $s$ matters twice. The progressions cut the interval length by $s$, but the frequency separation improves by a factor $s^2$.


## 3. Where to divide the primes

Sort the $k$ prime factors of $R$ in increasing order. Write $h_j$ for the log of the $j$th prime, and $b_j=\sum_{i\le j} h_i$, with $b_0=0$. Put
$$
 a=\frac1{0.11-2\xi},\qquad u=1+\frac1{0.61(1-\xi)},\qquad
 G_1=u,\qquad G_{j+1}=(1+a)G_j+1 .
$$
To save a factor $e^{-T}$ in (3), apart from the overhead, we need one split with
$$
 h_j>\max(a b_{j-1}+T,uT). \tag{4}
$$
Indeed $B$ is the product of all earlier primes. We can then choose
$$
 \log Y=\max(a\log B,(u-1)T).
$$
All remaining primes exceed $Y e^T$, so their dyadic intervals have lower endpoints at least $Y e^T/2$. The scale depends only on $B,T$ and the fixed constants. Both terms in (3) are $O(e^{-T})$. We use only $T$ exceeding some positive power of $L$.

If no split works, $b_1\le uT$ and induction gives $b_j\le G_j T$. Indeed
$$
 b_{j+1}\le b_j+\max(a b_j+T,uT)
 \le G_j T+(aG_j+1)T
$$
since $G_j\ge u$ and $a>1$. But $b_k>L$. Consequently **any** $T$ with $G_kT\le L$ admits a split.

For fixed $k$ take $T=L/G_k$. As $\xi\downarrow0$, $G_k\to F_k$. Choose $\xi$ small enough that $1/G_k>1/F_k-\epsilon/2$. For (2) choose $\xi>0$ small enough that $1-c\log(1+a)>\delta$ and take $T=L^{\delta'}$ with
$$
 \delta<\delta'<1-c\log(1+a).
$$
Then $G_k\ll(1+a)^k\ll L^{c\log(1+a)}$ so that again $G_k T<L$ for large $X$.

## 4. Summation

Count reciprocal weight $1/R$ first. For a fixed $B$, divide the estimate (3) times the box volume by $B\prod_i U_i$. With $k=O(W)$ the total number of exponent choices, dyadic boxes, splits, values of $k$ and parameter pairs for each $B$ is $\exp(O_A(W^2))$, since each coordinate has $O_A(L)$ exponent choices and $O(L)$ intervals. Summing $1/B$ costs $O(L)$. The remaining weight on this scale is at most
$$
 \exp(-T+O_{A,\nu,\xi}(W^2)).
$$
Restore the excluded returns, of weight $O_A(X^{-1/8}L^{O_A(1)})$ when $k\ge2$ and absent for $k=1$. For fixed $k$ multiply by $2X$ and sum dyadic intervals downwards, giving (1). For growing $k$ sum upwards. The tail of $\sum_{j\ge0}\exp(-(L+j\log2)^{\delta'}/2)$ is $O(\exp(-L^\delta))$ by integral comparison since $\delta'>\delta$. This proves (2).

## Checks and limits

The [audit](audit_few_supports.py) checks the numerical margins, the prefix recursion and a small Fourier example. The [character audit](audit_all_supports.py) exercises the common algebraic input. Neither computation proves a limiting estimate. The arguments depend on the inputs listed in [the support proof](all-supports.md#checks-and-dependencies) and are outside the current Lean verification.

Convergence allows infinitely many exceptional supports. The estimate also does not control the reciprocal sum with the restriction on $\omega(R)$ removed. Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex helped develop, test and write the arguments. No priority claim is made.
