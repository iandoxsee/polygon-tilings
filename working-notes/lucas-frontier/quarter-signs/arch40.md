# Comparing all primitive labels with the exact cyclotomic mass

**Conditional research calculation.** Assume the estimated repeated mass in [cover40](cover40.md), including its field and local hypotheses. Under that input I obtain, uniformly in the [admissible Lucas pair](scale39.md),

$$
 n\ge1{,}500{,}000\quad\Longrightarrow\quad
 \log S_n > 0.011\varphi(n)h,
$$

where $S_n$ is the product of the simple primitive primes, odd and coprime to $QD$, and $h=\log\max(|\alpha|,|\beta|)\ge1/3$. This calculation uses the published two-logarithm bound of Voutier and the arithmetic certificates below. The explicit gain is conditional on the proposed degree-30 estimate. No full Lean proof of this cutoff is claimed.

## 1. The lower bound

Set $a=\alpha/\beta$, $T$ the logarithm of the primitive part including multiplicities, $W=2^{\omega(n)-1}$ and $L=\log n$. Here $\omega$ counts distinct prime factors. We use
$$
 T\ \ge\ \varphi(n)h - h[E+3(WL+L+5)] .                         \tag{1}
$$

Indeed the homogeneous cyclotomic value has absolute value at most $n\exp(T)$ by [Riasat, Proposition 3.1](https://arxiv.org/pdf/2611.20650#page=7). The initial occurrence of any odd $p\mid D$ is at $p$. When $n=p>30$ its valuation there is one by expanding $((P+\sqrt D)^p-(P-\sqrt D)^p)/(2^p\sqrt D)$ modulo $p^2$. Every old prime dividing the cyclotomic value divides $n$ with exponent one, including 2 in this range. Primes of $Q$ are absent.

For real roots invert $a$ if necessary so $|a|<1$. In the Möbius product for $\Phi_n(a)$ every numerator is at least $1-|a|\ge\exp(-2h-2\log2)$ by the product formula for $1\pm a$, every denominator at most two. This costs at most $W(2h+3\log 2)$, covered by (1) with $E=0$ here.

For nonreal roots use [angle33, inequality (1)](angle33.md). The loss from the cyclotomic product is at most $(W-1)L+\log 2+\log^-|1-a^n|$, where $\log^-x=\max(0,-\log x)$. We can take

* $E=179(L/2+1.18)^2$ if $h\ge4$,
* $E=150$ if $h<4$ and $n\le10^8$,
* $E=12\cdot179(L/2+1.18)^2$ otherwise.

For the first and third bounds apply [Voutier III, Theorem 2(i)](https://arxiv.org/pdf/1211.3108#page=2) to $a^r$ for $r=1,12$ respectively. In degree two the required $2rh>8$ holds since $\exp(8)$ is strictly between 2980 and 2981 and $h=\frac12\log Q$. The power is still quadratic as it is nonreal. With $b_2=n$ and $b_1$ the nearest even integer to $n\arg(a^r)/\pi$ we have $|b_1|\le n$ and the form has modulus at most $\pi$. Apply the chord inequality and $|1-a^{rn}|\le r|1-a^n|$. This gives $|1-a^n|>(2r)^{-1}\exp(-rh\cdot178.88(L/2+1.18)^2)$, including the rounding allowance of (1).

For the second bound the script reruns the rational angular certificates of [angle33.py](angle33.py) with $N=10^8$. All 131,838 normalized inputs $2\le Q\le2980$, $0<P<2\sqrt Q$ with $\gcd(P,Q)=1$ are covered. The sign of $P$ or conjugation only inverts $a$. For $x=\arccos(|P|/(2\sqrt Q))/\pi$, a reduced approximant $c/b$ with $N<b\le10^{15}$ and $|x-c/b|<1/(2Nb)$ gives $\|nx\|>1/(2b)$ and hence $|1-a^n|>2\cdot10^{-15}$. This costs less than $150h$. The Taylor and rational checks validate each proposal independently of the floating-point proposal routine.

## 2. Sum all labels

Choose any squarefree $m\mid n$, $k=n/m$, and let
$$
 H=\varphi(m)kh,\qquad
 \rho=\frac{\varphi(n)}{k\varphi(m)}
      =\prod_{q\mid n,\ q\nmid m,\ q\ {\rm prime}}(1-1/q).
$$
Use **every** primitive $m$-th root $\zeta$ as a label for $X=a^k/\zeta$. At every place above a primitive prime $p$, the ratio $a$ reduces to order $n$, hence $p\nmid n$ and $p>5$. Exactly one label makes $X\equiv1$. For this label and any chosen $d\in\{1,3,5,15\}$ exactly one of the $d$ branches $y^d=X$ has $y\equiv1$. By the two factorizations of $a^n-1$ and $X-1$, the valuation of $y-1$ there is exactly that of $U_n$. Work in a common Galois extension for all labels and branches, with weights $n_v$ summing to one over each prime. This counts each repeated primitive valuation exactly once before any upper estimates. In particular no orbit-size correction, union bound over old ranks or small-prime allowance beyond (1) is needed.

For $d=1$ keep the one good branch. For $d>1$ keep $d-1$ good branches and pay for the discarded one by $h(y-1)\le kh/d+\log2$. Write $r_d=\max(1,d-1)$ and define
$$
 g_d=0.3239r_d/d,\qquad
 F_d=r_d[(K_d+20.3\log m)/h+10.15]+\mathbf1_{d>1}/h.
$$
Here $K_d$ are the constants in [cover40](cover40.md). The contribution of one label is at most $(1-g_d)kh+hF_d$ as long as $k\ge30d$. Use $d=1$ whenever $X$ lacks a thirtieth root in $B_0=\mathbb Q(\zeta_{30},a,\zeta_m)$. Its resulting bound is at least as strong as any displayed $d>1$ bound. Otherwise choose any of $3,5,15$.

Three facts improve this estimate.

* We include 5 in $m$ whenever $5\mid n$. Then every label permits $d=1$ by [cover40](cover40.md).
* When $5\nmid n$ and $X$ has a thirtieth root in $B_0$, then $a$ has a fifth root in $B_0$ because $5\nmid mk$. In fact it has one in $\mathbb Q(a)$. Choose an automorphism $\sigma$ over $\mathbb Q(a)$ moving $\zeta_5$. Multiply a fifth root by a suitable fifth root of unity to obtain a root fixed by $\sigma$, possible since $\sigma$ acts nontrivially on the cyclic group of prime order five. Every automorphism over $\mathbb Q(a)$ commutes with $\sigma$, so the image divided by the adjusted root is a fifth root of unity fixed by $\sigma$ and equals one. Every nontorsion nonzero number of degree at most two has height at least $1/3$. This follows from the Mahler measure of the primitive polynomial, which is at least 2 if the leading or constant coefficient has absolute value at least 2, and at least the golden ratio in the remaining nontorsion quadratic unit case. Thus $h\ge5/3$ is necessary.
* When $3\mid m$, pair the two primitive third-root choices keeping the other factors fixed. At most one of the two labels can require $d>1$, since the quotient of their putative thirtieth roots would force $\mu_9\subset B_0$, impossible by the intersection in cover40. Thus for an otherwise necessary $d>1$ bound we may average $(g_d,F_d)$ with $(g_1,F_1)$.

With $g,F$ the resulting uniform or averaged bounds,
$$
 T\le\log S_n+(1-g)H+\varphi(m)h F.
$$
Comparing with (1), the following single numerical test suffices:
$$
 \rho-1+g-\frac{m F}{n}
 -\frac{m}{\varphi(m)n}\big[E+3(WL+L+5)\big]>0.011.          \tag{2}
$$
Indeed this gives $\log S_n>0.011H\ge0.011\varphi(n)h$.

## 3. A finite certificate and an infinite tail

[The script](audit-arch40.py) checks (2) on the full intervals $[1500000,10^8]$ and $[10^8,10^{16}]$. On each interval $[N,U]$ record the subset of primes up to $B$ dividing $n$, with product $m_0$, and the number $j$ of other distinct primes. Use $B=13,17$ respectively. Replace those $j$ primes by the first $j$ primes above $B$, with product $R$. For every $m\mid m_0$ this only decreases $\rho$. Also $n\ge\max(N,m_0R)$. Check the test at this lower endpoint, using the true number of distinct primes for $W$. This suffices since each of $1/n$, $L/n$ and $L^2/n$ decreases here. Upper bounds for logarithms are rounded up to hundredths with the rational intervals in [audit39](audit39.py).

Split the height into $[1/3,5/3)$, $[5/3,4)$ and $[4,\infty)$. Use each lower endpoint for the fees, and the appropriate bound on $E$ throughout the interval. The program maximizes the guaranteed slack over all permitted $m,d$ for each row. It rejects $k<30d$ and requires $5\mid m$ if $5\mid m_0$. The smallest certified left side of (2) exceeds $0.011888$ on the first interval and $0.043368$ on the second. These are worst-case comparisons, independent of the actual large primes or their exponents.

For $n\ge10^{16}$ use the initial product $m$ from [spectral39 §1](spectral39.md), where $k\ge10^5L$ and $\rho>1-0.142$ by the omitted-prime sum. Take the conservative $d=15$ budget regardless of rotation. Then $g>0.302$, $F\le1100L$ since $L>36$, and $mF/n\le0.011$. Also $E<700L^2$, $m/\varphi(m)\le2(1+L)$ by squarefreeness as in spectral39 §4, and $W\le1.5n^{1/3}$ by checking primes up to 7 and using $2\le p^{1/3}$ thereafter. Thus the last term in (2) is at most
$$
 2(1+L)(700 L^2+4.5 n^{1/3}L+3L+15)/n<0.001.
$$
The bound follows at $10^{16}$ with $L<37$, $n^{1/3}<220000$, and each summand decreases thereafter. This proves (2) on the entire remaining tail.

## Verification scope

Use **python3 audit-arch40.py --angles** with mpmath installed. With the project's Lean environment set up as for [scale39](scale39.md), compile **Arch40.lean** and run leanchecker on its output directory. The [log](arch40-checks.txt) records the interval and angle counts and replay. The [Lean statements](Arch40.lean) verify the third-label incompatibility given the roots-of-unity constraint, the commuting-automorphism implication given one fixed root, and the aggregate numerical implication from the two mass inequalities and budget. The number-theoretic inputs and universal interval check remain a paper argument with arithmetic code.

The bottleneck near 31 is real. Even the best gain $0.3239$ leaves no room at $k=31$ for a per-branch allowance of $K_1/h+10.15$, especially at small height. The aggregate bound above uses no extra gain for even multiplicities since a primitive part composed exclusively of exact squares of different primes cannot be charged as fourth powers.
