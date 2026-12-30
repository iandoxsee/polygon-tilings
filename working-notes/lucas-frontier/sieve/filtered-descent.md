# Euclidean descent with a composite smaller modulus

**Proof draft for review.** Keep the [returning-prime hypotheses](lower-overlap.md), so the odd radical is $m=Mq$, $q$ its largest prime, $M\ge5$, $Q\equiv2\bmod4$, the coefficients are coprime, the roots nonreal and the index outside $m,2m,4m$. Suppose a witness is missing and the old prime $q$ has odd valuation in the cyclotomic factor. Use the [odd lists](odd-triangle.md)
$$
 X=m-2K-2,\quad J=\lfloor K/q\rfloor,\quad D=\min(K\bmod M,M-1-(K\bmod M)),
 \quad Y=M-2J-2,\quad Z=M-2D-2,\quad \alpha=Z/M.
$$

**Before.** The [Euclidean argument](odd-descent.md) assumed $M$ prime. It used that all small multipliers are units and all odd positions through $Y$ are available.

**Here.** Fix $0<\varepsilon<1/4$ and $\kappa>0$. Assume $X\le m^{1-\varepsilon}$ and every prime factor of $M$ is at least $m^\kappa$. For any $0<\delta<\min(\kappa,\varepsilon/4)$, when $m$ is sufficiently large in terms of these parameters there are integers
$$
 1\le b\le m^\delta,\quad 0<r<b,\quad r\text{ odd},\qquad |bZ-rM|\le m^\delta Y .
$$
The number of primes in $M$ is bounded by $1/\kappa$. The total length in the real coordinate $\alpha$ is $O(m^{2\delta-\varepsilon})$. This does not measure the frequency of actual failures.

**Idea.** Sum the folded counts over all odd multipliers, including nonunits of the auxiliary modulus. A position then matters only through its greatest common divisor with that modulus. Introducing a prime $t$ in the modulus isolates a moving list through $Y/t$. The first position of this list always survives the coprimality filter.

![Counting a position by its common divisor with the denominator](filtered-descent.svg)

## 1. The exact identity

Suppose the assertion fails along an unbounded sequence. Put $N=\lfloor m^\delta\rfloor$. As in [odd descent](odd-descent.md#1-the-finite-implication), the simultaneous endpoint bounds apply with bounded support and give $X\ge q$, $1\le Y\le X/q$ and $\min(\alpha,1-\alpha)>m^{-\eta}$ eventually for every fixed $\eta>0$.

The finite implication there applies with $M$ in place of $p$ and with the filter $(y,M)=1$ throughout. Indeed all positive entries up to $N$ are units, $2N<M$, $2NX<m$, and every odd integer has distance greater than $NY/M$ from $b\alpha$ for $1\le b\le N$. The step choosing $a$ to represent $b-Mu$ up to sign also works. Hence
$$
 \sum_{\substack{1\le y\le Y\\(y,2M)=1}}[|uy|_{2b}\le b\alpha]=0\pmod2
                \qquad (1\le b\le N,\ u\text{ odd}).                 \tag{1}
$$
If $Y=m^{o(1)}$, the filter removes nothing. For $b=N$, use $u=1$ and then the least odd $u>b\alpha/Y$. This changes only the last hit, since $b\alpha>Y^2$ and $b(1-\alpha)>2Y$ eventually. Pass to a subsequence with $Y\ge m^\gamma$ for some $\gamma>0$ otherwise.

For odd $b$ sum (1) over odd $1\le u<b$. Write $L(x)$ for the parity of the number of positive odd integers at most $x$ for $x\ge0$. It is periodic modulo four. The result in the binary field is
$$
                  \sum_{(y,2M)=1,\ 1\le y\le Y}
                       L\left(\frac{b\alpha}{(y,b)}\right)=0.          \tag{2}
$$
Indeed put $h=(y,b)$. Among all odd residues modulo $2b$, multiplication by $y$ hits each odd multiple of $h$ precisely $h$ times. Opposite classes give opposite products and the fixed class $b$ maps to $b$, outside the cutoff. Thus each allowed positive magnitude has the odd multiplicity $h$ in the half list. For example at $b=15$, $y=3$ and $\alpha=3/5$, the magnitudes are $3,9,15,9,3,3,9$, giving six hits.

Fix an odd integer $g>0$ and let $t>g$ be a prime with $gt\le N$. Since $t\nmid M$, (2) for $b=gt$ becomes
$$
 0=\sum_{\substack{y\le Y\\(y,2M)=1}} L(t\alpha g/(y,g))+
 \sum_{\substack{j\le Y/t\\(j,2M)=1}}
  \big[L(t\alpha g/(j,g))+L(\alpha g/(j,g))\big].                 \tag{3}
$$
All lists start at 1. The first sum initially treats $t$ as if it divided no position. The second corrects the terms $y=tj$. We will make the bit at $j=1$ equal to one while fixing the first sum.

## 2. The exceptional slope two thirds

We first rule out $|\alpha-2/3|\le m^{-\eta}$ along a subsequence for any fixed $\eta>0$. Take odd $t$ of size $T=m^\tau$ with $0<\tau<\min(\delta,\eta,\varepsilon)/3$, and use vertices $t,t+2,t+4$. For a denominator $b$ at a vertex and neighboring numerator $a$, the lower test on a position $y$ is
$$
 |k+ay/M|_{2b}\le b\alpha,\qquad k\equiv(b-ay)/M\bmod 2b .
$$
Use modular division. For now replace this by $|k|_{2b}<2b/3$. Only equality at the rational threshold can change a bit since $b|\alpha-2/3|+aY/M=o(1)$. For odd $a$ the residue $k$ is even and equals $-(a-b)y/M$ modulo $2b$. Thus the modified count depends only on the unsigned difference 2 or 4.

At a vertex with both differences, write $z=k/b$ for the difference 2. Then the bit for 4 uses $2z$ up to sign. Put $G_c(z)=[|z|_2<c]$. Off the boundary,
$$
 G_{2/3}(z)+G_{2/3}(2z)=1+G_{1/3}(z)\pmod2.
$$
The right side is the test for numerator 2, because its residue is shifted by $b$ up to sign. Its sum is zero by the opposite-parity descent in §1 (the vanishing of every folded count before the alignment step). The equality $|z|_2=1/3$ is impossible since $k$ is even and $b$ odd. At $|z|_2=2/3$ the identity may need a correction. At the middle vertex the two modified counts agree exactly.

Add the three mixed comparisons of [the odd triangle](odd-triangle.md#1-the-exact-test). The top edges count odd units through $X/\max(a,b)$ by no wrap and pairwise coprimality. The two counts through $X/(t+4)$ cancel. Thus the parity through $X/(t+2)$ consists solely of boundary corrections.

Here are details ensuring that these corrections cannot carry the main variation. At equality $3\mid b$, $k\equiv\sigma 2b/3\bmod 2b$, $\sigma=\pm1$. As $(a,b)=1$, we have $y=bn/3$ with $n$ odd,
$$
 an\equiv3-\sigma 2M\bmod6,\quad n\le3Y/b,\quad (n,M)=1 .
$$
The actual count accepts this boundary precisely when $\sigma an\le3Z-2M$. The possible correction to the displayed binary identity just counts the equality itself. In either case, fix $t$ modulo six and pass to a subsequence fixing $M$ modulo six. Inclusion-exclusion for $M$ gives a bounded list of residue class counts with endpoints of the form $U/(t+i)$, $i=0,2,4$, with $U=O(Y+|3Z-2M|)=o(X)$, since $M<q\le X$. Comparisons of the two endpoints switch at most once. As in [the rational lift proof](rational-lifts.md), restrict $t/T$ to a fixed subinterval of $(1,2)$ after taking subsequences. The leading parity of the positive odd integers through $X/(t+2)$ is fair and independent of all these corrections. The same argument includes the deletion terms from the upper coprimality filter, with numerators $X/d=o(X)$ for $d>1$ dividing $m$. Indeed each prime divisor grows at least as $m^\kappa$, the number of terms is bounded, and $X/T$ grows to infinity at most as a fixed power of $T$. This contradicts the required parity.

## 3. A reciprocal phase on primes

We give details because sampling over primes requires more than the integer estimate used earlier. Write $e(x)=\exp(2\pi i x)$. For fixed $\rho>0$ and $C>\rho$,
$$
 \sum_{T<t\le 2T,\ t\ {\rm prime}} e(A/t+\theta t)=o(T/\log T)
 \quad\text{uniformly for}\quad T^\rho\le |A|/T\le T^C,\quad\theta\in\mathbb R. \tag{4}
$$
This holds also on subintervals and in any fixed progression by additive characters.

For clarity use the classical second derivative estimate for exponential sums and Vaughan's identity (see e.g. Iwaniec and Kowalski, *Analytic Number Theory*). The inner sums over $v\asymp V$, $T^{1/5}\ll V\ll T$, with phase $B/v+\xi v$ save a fixed power of $T$ over $V$ provided $T^{\rho'}\ll H=|B|/V\ll T^{C'}$ for fixed positive exponents. To verify this choose a fixed integer $l>10(C'+1)$ and apply $l-2$ van der Corput differences with shifts from 1 through $R=\lfloor VH^{-1/l}\rfloor$. Discard shifts below $R H^{-1/l^2}$, costing a power-saving fraction at each step. The final second derivative has constant sign and magnitude comparable to
$$
 \lambda= H V^{-l}\prod_{i=1}^{l-2}h_i .
$$
This follows by integrating the $l$th derivative, since the total shift is $o(V)$. Thus $H^{1/l}\ll V^2\lambda\ll H^{2/l}$. The second derivative estimate $O(V\sqrt\lambda+1/\sqrt\lambda)$ saves a power. Iterating the differencing inequality preserves a power saving since $R$ grows polynomially. All bounds hold on subintervals.

For the von Mangoldt weight use $U=V_0=T^{1/4}$. With Dirichlet convolution and subscripts denoting truncation, expand
$$
 \Lambda=\Lambda_{\le U}+\mu_{\le V_0}*\log
 -\mu_{\le V_0}*\Lambda_{\le U}*1
 +(\mu_{>V_0}*1)*\Lambda_{>U}.
$$
The first term vanishes in range. In the next two, fix a product $u\le T^{1/2}$ and use the inner estimate with $v\asymp T/u$ and $B=A/u$, removing the logarithm by partial summation. Coefficients are $T^{o(1)}$ by the divisor bound.

In each dyadic box of the last term write $uv\asymp T$, $u\asymp W$, $v\asymp V$, both sizes $\gg T^{1/4}$. Apply Cauchy in $v$ and expand the square. Pairs $|u-u'|\le W T^{-\sigma}$ cost a power-saving fraction by the trivial bound, taking $0<\sigma<\min(1/8,\rho/2)$. Otherwise the inner estimate applies with $B=A(1/u-1/u')$, since $|B|/V\gg T^{\rho-\sigma}$. The product restrictions leave an interval. This gives a power saving over $T$ after Cauchy even with divisor bounds and logarithmic factors. Removing higher prime powers and partial summation give (4).

## 4. Choosing the odd multiplier g

Fix the number of prime factors of $M$ along a subsequence and arrange that all the ratios $\log(Y/d)/\log m$ have limits for $d\mid M$, indexing divisors by subsets. Choose $T=m^\tau$ with $0<\tau<\min(\gamma,\delta)$ distinct from these finitely many limits. For primes $T<t\le 2T$ every fixed $g$ eventually meets $gt\le N$. We show that for some fixed odd $g$ there is a positive limiting proportion of these primes on which the vectors
$$
         (L(u t\alpha),L(u\alpha))_{u\mid g}
$$
are fixed and $L(gt\alpha)\ne L(g\alpha)$. We allow further subsequences and a fixed reduced progression for $t$. We choose by intervals in $t\alpha\bmod4$ with boundaries of limiting measure zero, or by imposing just the progression.

For clarity, approximate $\alpha/4$ by $a/d$ in lowest terms with $d\le\sqrt T$ and $|\alpha/4-a/d|\le 2/(d\sqrt T)$ by Dirichlet. Write the error as $\xi$. If $d\to\infty$ or $T|\xi|\to\infty$, every weak limit of $t\alpha\bmod4$ over the primes is nonatomic. Here are details using the classical Brun–Titchmarsh inequality for a reduced progression of modulus $d$ in an interval of length $H>d$, with upper bound $2H/(\varphi(d)\log(H/d))$.

* If $T|\xi|\to\infty$, in each reduced class the preimage of a fixed arc of length $\lambda$ on the unit circle under $t\mapsto t\alpha/4$ lies in $O(T|\xi|)$ intervals of length $\lambda/|\xi|\gg_\lambda d\sqrt T$. Summing the inequality over classes gives $O(\lambda T/\log T)$ with an absolute limiting constant.
* If $T|\xi|$ stays bounded and $d\to\infty$, split the range into a fixed number of equal intervals so the drift on each is at most $\lambda$. In each interval at most $3\lambda\varphi(d)+O(2^{\omega(d)})$ reduced classes qualify by inclusion-exclusion, since multiplication by $a$ permutes them. The error is $o(\varphi(d))$. Summing again gives the same limiting bound. The prime number theorem gives the desired assertion about normalized limits.

Take a subsequence fixing $L(u\alpha)$ for every positive odd $u$ by diagonal extraction. For almost every limiting phase $x$ some odd $g$ satisfies $L(gx)\ne L(g\alpha)$ with the right side interpreted as that fixed bit. Indeed any two phases realizing the prescribed infinite string cannot be rationally independent together with 1 after scaling by four. Otherwise their simultaneous odd multiples would be dense on the two circles by Kronecker's theorem. Fixing one irrational realization therefore leaves at most countably many others. This proves the assertion by nonatomicity and countable union. For the selected $g$, restrict further to one open arc of positive limiting measure avoiding the finitely many discontinuities.

It remains to treat bounded $d$ with $T|\xi|$ bounded. Write $\alpha=\beta+4\xi$ with $\beta$ fixed rational after extraction, and $T\xi\to c$. If $c\ne0$, the prime number theorem in the fixed reduced classes modulo $d$ gives a nonatomic limit by the linear drift on $t/T\in[1,2]$, and the preceding reasoning applies. If $c=0$, $\beta$ cannot be 0 or 1 by the endpoint bounds, or $2/3$ by §2. Write $\beta=r/f$ in lowest terms.

* For odd $r$, choose $g=1$ and $t\equiv 2f+1\bmod 4f$. Then $t\alpha$ tends modulo four to $2+\beta$, giving the opposite bit.
* For even $r=2a'$ the denominator $f$ is odd and at least five. If $a'$ is odd choose odd $g$ with $ga'\equiv1\bmod 2f$ and $t\equiv f-2\bmod 2f$. Otherwise choose odd $g$ with $ga'\equiv2\bmod 2f$ and a reduced class $2t\equiv f-1\bmod 2f$. In either case $L(g\beta)=0$ and $L(gt\beta)=1$. All multiples of $\beta$ avoid odd integer boundaries.

The progressions are reduced and of fixed modulus, so have positive relative density by the prime number theorem for progressions.

## 5. Why the first position wins

Fix the vector from §4. Pass to a subsequence fixing the parity of the first sum in (3). The second sum counts, with the filter $(j,M)=1$, a fixed binary weight $w(j)$ periodic modulo $2g$, zero on even integers, with $w(1)=1$. Inclusion-exclusion gives the sum over $d\mid M$ of
$$
                \sum_{i\le Y/(dt)} w(di) \pmod2 .
$$
Fix $d\bmod 2g$ on a subsequence. Each count is a periodic step function of $Y/(dt)$ with period $4g$. Terms with $Y/(dT)\to0$ vanish. All remaining coordinates are individually uniform modulo $4g$ by (4), since their scales grow by a fixed power of $T$ by the choice of $\tau$. This remains true jointly with the chosen phase restriction in §4, by applying (4) with the extra linear frequency in $t$ and taking weak limits. If only a fixed progression was used, use (4) on it.

The leading coordinate $Y/t$ is independent in the limit of all the others together and of the linear phase. Indeed for any fixed Fourier combination using it with nonzero frequency, the reciprocal numerator is asymptotic to a nonzero constant times $Y$, since all $d>1$ grow. Thus (4) applies again. All discontinuities have limiting measure zero. The leading step function takes both parities on intervals of positive length because of its jump at 1. It cannot be canceled identically by the other terms. This contradicts (3).

The proof uses the lower bound on prime factors both for the Euclidean swaps and for the separation of the leading frequency. Small fixed prime factors are still a problem. The analytic arguments and the arithmetic inputs require independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

## 6. Removing all fixed rational centers

Under the same large-factor assumption, fix $0<\beta=r/d<1$ in lowest terms and $\eta>0$. A failure with $X\le m^{1-\varepsilon}$ and $|\alpha-\beta|\le m^{-\eta}$ is impossible for sufficiently large $m$ depending on these parameters, $\beta$ and $\kappa$.

For even $r$ apply the theorem above with $\delta$ also smaller than $\eta/2$. Its odd-numerator approximation differs from $\beta$ by at least $1/(d m^\delta)$, impossible. For odd $r$ use [the fixed rational proof](rational-lifts.md), §§1–4, with $M$ replacing $p$. Here are the changes needed to justify this use.

* Reduce the exponent of the multiplier scale to $\min(\kappa,\varepsilon,\eta)/4$. Every positive entry in its bounded list of swaps and folds is then smaller than every prime factor of $M$. All modular divisions are valid. Keep $(y,M)=1$ in the lower sums. The lifting permutation still works position by position because $y$ is odd.
* In a boundary correction with $y=bn/d$, $d\mid b$, the filter is exactly $(n,M)=1$ since $b$ is a unit. Apply inclusion-exclusion. Each divisor of $M$ is eventually prime to $2d$ and has fixed residue modulo $2d$ after passing to a subsequence. The new endpoints have the original smaller numerators divided by that divisor, still $o(X)$ since $Y\le X/q$ and $M<q\le X$.
* In the top count each deletion term has numerator $X/a$ for $a>1$ dividing $m$. All are $o(X)$, and there are boundedly many terms in both lists. The independence argument in §4 of the fixed rational proof is unchanged.

There is no circular dependence. Section 2 here uses only the reciprocal-phase comparison for a finite list of affine denominators, independently of any rational exclusion theorem. This extension still leaves approximants with growing denominator.

The [finite audit](audit_filtered_descent.py) checks the gcd multiplicities, prime correction and mixed counts including ties. [FoldedLifts.lean](FoldedLifts.lean) checks the local doubling rule, the two-thirds tie and the scaled boundary inequality. The analytic estimates are outside these checks.
