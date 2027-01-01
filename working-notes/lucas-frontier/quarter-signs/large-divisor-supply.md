# Explicit supply of primes with a large divisor of the predecessor

[Local dimension](local-dimension.md) · [Earlier effective window](effective-granville.md) · [Arithmetic checks](audit-large-divisor.py)

**Paper proof for independent review.** This is an auxiliary-prime supply estimate. It makes no assumption on class groups and gives no control over which moduli have small class rank. Its quantitative threshold matters. An asymptotic theorem with an unspecified starting point could give information only beyond the existing uniform cutoff.

## Statement

Let $L=\log x\ge10^8$. Write $\delta=10^{-5}$, and for a prime $p$ set
$$
 \mathcal L_p(x)=\{\ell\le x:\ell\text{ prime},\ \ell\equiv1\bmod p\},
 \qquad W_p(x)=\sum_{\ell\in\mathcal L_p(x)}\log\ell .
$$
Then
$$
 \boxed{\quad
 \sum_{\substack{p\ \mathrm{prime}\\x^{0.58}<p\le x^{1-\delta}}}
   (\log p)\,|\mathcal L_p(x)| \ \ge\ 0.02x .
 \quad} \tag{1}
$$
The same lower bound holds with $W_p(x)$ in the summand. For these moduli $x<p^{50/29}$, strictly below $p^2$. No prime $\ell$ contributes twice to (1), since the product of two such divisors would exceed $x$.

The proof uses the classical **Brun–Titchmarsh inequality** in the Montgomery–Vaughan form
$$
 \pi(x;d,a)\le\frac{2x}{\varphi(d)\log(x/d)}\qquad
 (1\le d<x,\ (a,d)=1).
$$
See H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134. We give the other estimates with their constants. In particular there is no exceptional-zero or ineffective threshold in the average over prime moduli. We use the Vaughan identity, a large sieve calculation and a two-linear-form upper sieve.

## 1. Elementary estimates

Write $\theta(y)=\sum_{p\le y}\log p$, $\psi(y)=\sum_{n\le y}\Lambda(n)$ with $\Lambda(p^j)=\log p$ for primes $p$ and $j\ge1$, and zero otherwise. For $y\ge2$,
$$
 \psi(y)\le3y,\qquad
 \log y-2\le A(y):=\sum_{p\le y}\frac{\log p}{p-1}\le\log y+10.
 \tag{2}
$$
Indeed $\psi(2n)-\psi(n)\le\log\binom{2n}n\le2n\log2$ by Legendre's formula, since all terms in the difference of floors are nonnegative and powers in $(n,2n]$ contribute one copy. Sum at successive powers of two and round up, giving $4y\log2<3y$. For $m=\lfloor y\rfloor$, compare
$\log(m!)=\sum_{j\le m}\Lambda(j)\lfloor m/j\rfloor$
with $m\sum_{j\le m}\Lambda(j)/j$. The error is at most $\psi(m)$. For the lower bound use $\log(m!)\ge m(\log m-1)$. For the upper bound the missing powers in $A$ cost at most $\sum_{j\ge2}\log j/(j(j-1))<4$ by integral comparison.

At our large $x$ we have
$$
 \psi(x)\ge0.92x,\qquad
 \sum_{\ell\le x,\ \ell\ \mathrm{prime}}\log(\ell-1)\ge\psi(x)-0.0001x .
 \tag{3}
$$
For the first bound put $F(y)=\log(\lfloor y\rfloor!)$. The expression
$$
 F(x)-F(x/2)-F(x/3)-F(x/5)+F(x/30)
$$
is at most $\psi(x)$. Each weight on $\Lambda(j)$ is the 30-periodic function $a-\lfloor a/2\rfloor-\lfloor a/3\rfloor-\lfloor a/5\rfloor+\lfloor a/30\rfloor$ at $a=\lfloor x/j\rfloor$, taking only values 0 and 1. Comparing each factorial with the integral of $\log t$ gives
$|F(y)-y(\log y-1)|\le 1+2\log y$ for $y\ge2$. The main coefficient is
$\log(2)/2+\log(3)/3+\log(5)/5-\log(30)/30>0.921$.
For the second bound, $\psi(x)-\theta(x)\le3\sqrt x\, L/\log2$ and replacing $\log\ell$ by $\log(\ell-1)$ costs at most $2(1+L)$.

Factor each $\ell-1$ in (3). Terms from prime powers of exponent at least two cost at most $0.0001x$ in total. For $p^a\le\sqrt x$, Brun–Titchmarsh bounds the cost by
$$
 \frac{4x}{L}\sum_p\frac{\log p}{(p-1)^2}<40x/L ,
$$
using $\sum_{a\ge2}1/\varphi(p^a)=1/(p-1)^2$ and integral comparison. For $p^a>\sqrt x$ count integers by $x/p^a$. When $p\le x^{1/4}$ the geometric tail costs at most $2\sqrt x$ per prime before weighting. For larger $p$ use $2x/p^2$. Together these give at most $6x^{3/4}L$. Thus
$$
 \sum_{p\le x}(\log p)\pi(x;p,1)\ge\psi(x)-0.0002x .                \tag{4}
$$

## 2. The middle range without an exceptional modulus

We claim
$$
 \sum_{x^{0.005}<p\le x^{0.49}}(\log p)\pi(x;p,1)
 \le 0.485\,\psi(x)+0.001x .                                      \tag{5}
$$

### A large sieve inequality

For coefficients supported on positive integers $j\le 2M$ and any $R\ge1$,
$$
 \sum_{R<p\le2R}\sum_{\chi\bmod p,\ \chi\ne\chi_0}
  \left|\sum_j a_j\chi(j)\right|^2
 \le (4R^2+8\pi M)\sum_j |a_j|^2 .                                \tag{6}
$$
For each $p$ all the indicated characters are primitive. Writing $T(t)=\sum a_j e^{2\pi ijt}$, the Gauss sum identity and orthogonality bound the sum at $p$ by
$(p-1)p^{-1}\sum_{h=1}^{p-1}|T(h/p)|^2$.
Indeed the additive expansion of $\chi(j)$ has coefficients $\bar\chi(h)$ divided by a Gauss sum of magnitude $\sqrt p$, also giving zero for $p\mid j$. The fractions for all the primes are separated on the circle by $1/(4R^2)$. Around each use a disjoint interval of this length. The value of $|T|^2$ at its center is at most the interval mean plus the integral there of $2|T||T'|$. Summing, Cauchy–Schwarz and Parseval give (6), since $\|T'\|_2\le4\pi M\|T\|_2$.

### The weighted error

Take $U=x^{0.005}$. The error needed is bounded by
$$
 E=\sum_{U<p\le x^{0.49}}\frac{\log p}{p-1}
 \sum_{\chi\bmod p,\ \chi\ne\chi_0}
 \left|\sum_{j\le x}\Lambda(j)\chi(j)\right|.
$$
For Dirichlet convolution, write $1$ for the constant function and subscripts for truncation of the argument. Use
$$
 \Lambda=\Lambda_{\le U}
   +\mu_{\le U}*\log
   -\mu_{\le U}*1*\Lambda_{\le U}
   +\mu_{>U}*(1*\Lambda_{>U}).
$$
This follows by $\mu*1$ being the convolution identity and $1*\Lambda=\log$. For each nonprincipal character all partial sums are bounded by $p$, so partial summation bounds the log-weighted ones by $2pL$. The first three terms cost at most $5L^2 x^{0.99}$ in $E$, from the per-character bounds $UL,2UpL,U^2pL$ and $\sum_{p\le x^{0.49}}p\le x^{0.98}$.

In the last term put $a_m=\mu_{>U}(m)$ and $b_j=(1*\Lambda_{>U})(j)$, so $|a_m|\le1$, $0\le b_j\le L$. Partition the variables $p,m,j$ into intervals $(R,2R],(M,2M],(N,2N]$ respectively, starting all three at $U$ and doubling, truncating the prime range at its upper end. Restrict to boxes with $MN\le x$. There are at most $(2L)^3$ boxes.

To keep the boundary $mj\le x$, for each $m$ expand the indicator of $1\le j\le\min(\lfloor x/m\rfloor,\lfloor2N\rfloor)$ in the cyclic group of order $H=\lceil 2N\rceil+1$. With normalized Fourier coefficients $c_h(m)$ we have
$$
 |c_0(m)|\le1,\qquad |c_h(m)|\le\frac{1}{2\min(h,H-h)}
 \quad(1\le h<H)
$$
by the geometric sum, so $\sum_h\sup_m|c_h(m)|\le3L$. For each frequency apply Cauchy–Schwarz over primes and characters to the two sums with coefficients $a_m c_h(m)$ and $b_j e^{2\pi ihj/H}$ and then (6). Using $\log p/(p-1)\le2L/R$, the contribution of the box is bounded by
$$
 \frac{2L}{R}\,3L\,
 \sqrt{(4R^2+8\pi M)\,2M\,(4R^2+8\pi N)\,2NL^2}
 \le \frac{360 L^3}{R}\sqrt{MN}(R+\sqrt M)(R+\sqrt N).
$$
After expansion the four size factors are $R\sqrt{MN},M\sqrt N,N\sqrt M,MN/R$, each at most $x^{0.9975}$ by $R\le x^{0.49}$ and $M,N,R\ge U$. Thus
$$
 E\le 5L^2 x^{0.99}+12000 L^6 x^{0.9975}<10^{-6}x.
$$

Orthogonality and the principal-character upper bound give
$\sum_{U<p\le x^{0.49}}\log p\sum_{j\le x,\ j\equiv1\bmod p}\Lambda(j)
\le\psi(x)(0.485L+12)+E$
by (2). To count primes $\ell>x/L^3$ divide by $L-3\log L$. Smaller primes cost at most $x/L^2$, since the sum of the log weights of the distinct prime divisors of $\ell-1$ is at most $L$. This gives (5) using $\psi(x)\le3x$.

## 3. Very large prime factors

If $p>x^{1-\delta}$ and $p\mid\ell-1$, then $\ell=mp+1$ with $m$ even and $m\le x^\delta$. We show the contribution to (4) of this range is at most $0.023x$. This estimate avoids any independence assumption on primality of the two linear forms.

Fix such $m$, put $Y=x/m$, $z=Y^{0.21}$ and $y=Y^{0.05}$. For a prime $r\le z$ write $\rho(r)$ for the number of roots modulo $r$ of $a(ma+1)$. It is 1 for $r\mid m$ and 2 otherwise, always less than $r$ since $m$ is even. Put
$$
 w(r)=\rho(r)/r,\qquad h(r)=w(r)/(1-w(r)),
 \qquad G=\sum_{d\le z,\ d\ \mathrm{squarefree}} h(d),
$$
extending the three functions multiplicatively on squarefree integers.

The number of positive integers $a\le Y$ avoiding all these roots is at most $Y/G+z^4$. Here are the weights and error estimate. Work only with squarefree $d\le z$. Choose real $\lambda_d$ by the triangular equations
$$
 \sum_{d:\ k\mid d}\lambda_d w(d)=\mu(k)h(k)/G .
$$
Inversion gives
$$
 \lambda_d=\frac{\mu(d)h(d)}{G w(d)}
 \sum_{\substack{t\le z/d\\(t,d)=1\\t\ \mathrm{squarefree}}} h(t).
$$
Thus $\lambda_1=1$ and $|\lambda_d|\le1$, since $h(d)/w(d)=\sum_{s\mid d}h(s)$ and all products $st$ in the expanded sum are distinct squarefree integers at most $z$. For a surviving $a$, $\big(\sum_{d\mid a(ma+1)}\lambda_d\big)^2=1$. Sum this square over all $a\le Y$. The count at modulus $[d,e]$ is $Y w([d,e])$ with error at most $\rho([d,e])\le de\le z^2$ by CRT. The total error is at most $z^4$. The main coefficient is
$$
 \sum_{d,e}\lambda_d\lambda_e w([d,e])
 =\sum_k\frac{1}{h(k)}\left(\sum_{k\mid d}\lambda_d w(d)\right)^2
 =1/G,
$$
where the inner sum ranges over multiples $d$ of fixed $k$, by $1/w((d,e))=\sum_{k\mid(d,e)}1/h(k)$.

For the denominator, expand $\prod_{r\le y}(1+h(r))$ over primes, and normalize to a probability distribution on squarefree $d$ supported at those primes. The expected $\log d$ is
$\sum_{r\le y} w(r)\log r\le 2(\log y+10)<\frac12\log z$
by (2). Markov gives
$$
 G\ge\frac12\prod_{r\le y}(1-w(r))^{-1}
 \ge\frac{\varphi(m)}{2m}
   \left(\prod_{r\le y}(1-1/r)^{-1}\right)^2
 \ge\frac{\varphi(m)}{2m}(\log y)^2 .
$$
For the last step the Euler product includes the reciprocal of every integer through $y$.

All primes $a=p>x^{1-\delta}$ with $ma+1$ also prime pass this sieve since both exceed $z$. Their number is therefore bounded by
$$
 \frac{800x}{\varphi(m)(\log Y)^2}+Y^{0.84}
 \le\frac{810x}{\varphi(m)L^2}.
$$
Indeed $Y\ge x^{1-\delta}$, and $Y^{0.84}\le Y/L^2$. For any $Z\ge1$ we have
$$
 \sum_{m\le Z}1/\varphi(m)
 \le(1+\log Z)\prod_r(1+1/(r(r-1)))\le e(1+\log Z),
$$
by expanding $m/\varphi(m)=\sum_{d\mid m}\mu^2(d)/\varphi(d)$ and $\sum_{j\ge2}1/(j(j-1))=1$. Multiply by the weight bound $L$ and sum over $m\le x^\delta$ to obtain at most $810 e(\delta+1/L)x<0.023x$.

## 4. Completion

For $p\le x^{0.005}$ use Brun–Titchmarsh and (2) to get total weight at most
$$
 x\frac{2(0.005+10/L)}{1-0.005}<0.011x .
$$
Likewise split $x^{0.49}<p\le x^{0.58}$ at $x^{0.535}$. The cost is at most
$$
 2x(0.045+12/L)\left(\frac1{1-0.535}+\frac1{1-0.58}\right)
 <0.409x .
$$
Subtracting these two ranges, (5) and §3 from (4) leaves at least
$$
 (1-0.485)\psi(x)-(0.0002+0.001+0.023+0.011+0.409)x
 >0.02x ,
$$
as required. All numerical margins above hold at $L=10^8$ and improve thereafter. The polynomial factors against exponentials in the large sieve bound are covered by $L^6 x^{-0.0025}<10^{-12}$.

## 5. Matching a decreasing height cap

Here is a version retaining the size of each individual $p$. Let $0<\kappa\le1$ and $C>0$. Assume
$$
            C(1+L)\le 0.01x^\kappa .                             \tag{7}
$$
Then at least $0.01x^{0.58}/L$ primes $p$ in (1) satisfy
$$
                         W_p(x)>C p^{-\kappa}.                    \tag{8}
$$
Indeed the bad $p$ cost at most $C x^{1-\kappa}\sum_{j\le x}1/j\le0.01x$ in (1). Each $p$ contributes at most $(x/p)L<x^{0.42}L$ there, by counting multiples of $p$ in $\ell-1$.

For instance take $B=b^{10000}$ in the notation of the [effective window](effective-granville.md), $\kappa=0.999999$, $C=100\exp(1000B)$ and
$$
             \log x=(1+\delta/2)1000B/\kappa .
$$
Here $B\ge10^8$ already suffices for (7), since
$\log(10^4(1+L))\le0.005B$.
All supplied $p$ obey
$$
  0.58\log x < \log p\le(1-\delta)\log x
    < (1-\delta/2)1000B/\kappa .
$$
This places $p$ and $2p$ strictly above the lower index and below even the point at which the cap for the root-ratio height falls to one. The older cap alone still allows both small and large coefficients there. More specifically $\log(2p)<999.997B$, so the [fixed height criterion](HeightWindow.lean) with this $b$ cannot apply at an index $n=p,2p$ unless the root-ratio height exceeds $\exp(0.003B)$. It requires $\log(kh)\ge1000B$ and $k\le n$. This compares with the stated parameter choice. Changing the parameters changes the numerical window. Meanwhile (8) beats 100 times the earlier height cap at either index. Using (8) for Lucas sequences requires separate arithmetic information, for instance a bound on the relevant class rank together with the [local argument](local-dimension.md). Neither the rank requirement nor an intersection with any prescribed rank family follows from the supply estimate.

[Arithmetic checks](audit-large-divisor.py) verify the rounding and size margins at the lower limit, the floor identity, a finite convolution calculation and the diagonalized sieve inequality on small inputs. [suppliedMass](SupplyMass.lean) verifies the final finite counting implication with explicit inputs. The analytic estimates are outside Lean.
