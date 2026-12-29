# A sieve at prime indices and fixed multiples of primes

**Update.** The later [height argument](free-prime.md) gives a proposed effective finiteness proof for every fixed multiplier. This note records the earlier sieve approach.

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q<0$ and with the ratio of the two roots of $X^2-PX+Q$ of infinite order. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, call $n>1$ exceptional if no prime outside $\Delta$ first occurs there with odd multiplicity.

Fix a positive integer $M=2^a D$ with $D$ odd. As $X$ tends to infinity, the number of primes $p\le X$ for which $Mp$ is exceptional is

* $O_{P,Q,a}(\sqrt X\log X)$ if $D=1$, including prime indices themselves,
* $O_{P,Q,M,A}(X/(\log X)^A)$ for every fixed $D$ and every fixed $A>0$.

No uniformity in the multiplier is claimed. This leaves open whether the exceptional set is finite, even for $M=1$. The argument uses Hilbert reciprocity, Vinogradov's theorem on irrational rotations of the primes, the classical additive large sieve and the prime number theorem in fixed progressions.

## 1. Moving signs

Discard finitely many $p$ so $p>\max(3,D)$ and $p\nmid M\Delta U_M$. Put $m=Dp$, $N=Mp$. As in the sign comparison of the Fourier note, let $\zeta=e^{2\pi i/m}$, $\xi=\zeta+\zeta^{-1}$, $K=\mathbb Q(\xi)$, $V_i=\alpha^i+\beta^i$ with $\alpha,\beta$ the characteristic roots, and set
$$
 B=b+v\xi=\begin{cases}P^2-2Q-Q\xi & a=0,\\ V_{2s}+Q^s\xi & a>0,\quad s=2^{a-1}.\end{cases}
$$
Pairing inverse roots gives $N_{K/\mathbb Q}B=\beta^{\varphi(N)}\Phi_N(\alpha/\beta)$ for the ordinary cyclotomic polynomial. Indeed for $a>0$ the primitive $N$-th roots are exactly the $s$-th roots of negatives of primitive $m$-th roots.

At an exception every finite prime ideal valuation of $B$ is even. Here are the details. A prime $l$ of the norm is prime to $Q$, as the norm divides $U_N$. The reduced ratio has order $N/l^{v_l(N)}$ by reducing the cyclotomic polynomial, hence that order divides $l-1$ or $l+1$ by Frobenius. This excludes $l\mid M$, since $p$ is sufficiently large compared with the fixed primes of $M$. It excludes $l=p$, since that would give $p\mid\Delta U_M$. It also excludes $2$. All remaining primes have first index $N$ away from $\Delta$ and their exponents in $U_N$ are those in the norm, hence even. There is only one prime of $K$ over $l$ dividing $B$ and it has residue degree one, as $\xi=-b/v$ in the residue field and $\mathcal O_K=\mathbb Z[\xi]$.

Use the following reference $R$ congruent to $B$ modulo four, with $v_0=1$ or $-1$ congruent to $v$ in the third row.

| Case | $R$ |
|---|---|
| $P,Q$ odd, $v\equiv1\pmod4$ | $\xi-1$ |
| $P,Q$ odd, $v\equiv3\pmod4$ | $-1-\xi$ |
| $P$ even, $Q$ odd | $v_0(2+\xi)$ |
| $Q$ even, $4\mid v$ | $1$ |
| $Q$ even, $v\equiv2\pmod4$ | $5-2\xi$ |

The congruences follow from $V_{2s}=V_s^2-2Q^s$ and $V_s\equiv P\pmod2$ at dyadic $s$. Denote by $\rho$ the indicator of the last row.

For a prime $r\equiv1\pmod{12}$ with $r\nmid m$, take the real unit
$$
 E_r=\zeta^{(1-r)/2}\frac{1-\zeta^r}{1-\zeta}.
$$
Its inverse is integral by inverting $r$ modulo $m$. At embedding $j$ with $0<j<m/2$ coprime to $m$ its sign bit is $\lfloor rj/m\rfloor\bmod2$ by the sine quotient. At dyadic places $B,R$ are units, and $B/R\equiv1\pmod4$ gives a split or unramified square-root extension by reducing $T^2-T-(B/R-1)/4$. Thus the Hilbert symbol against the unit $E_r$ is trivial there.

At odd places only the reference can contribute. Both $2+\xi=(1+\zeta)(1+\zeta^{-1})$ and $\xi-1=\zeta^{-1}(1+\zeta^3)/(1+\zeta)$ are units by the odd-order identity $1+z=(1-z^2)/(1-z)$ for nontrivial roots. At any odd prime dividing $-1-\xi$, the reduced $\zeta$ satisfies $\zeta^2+\zeta+1=0$, and $E_r=1$ there by the geometric sum and $r\equiv1\pmod6$ (also in characteristic three). In the last row the norm of $R$ is $\Phi_m(2)$ and the trace reduces to $5/2$. The symmetric Laurent polynomial $E_r$ consequently evaluates at $\zeta=2$ to $2^{(1-r)/2}(2^r-1)$. By the same unique-prime argument as for $B$, the product of odd local symbols in this row is the Jacobi symbol
$$
 (-1)^{J_r(p)}=\left(\frac{2^r-1}{\Phi_{Dp}(2)}\right).
$$
The discarded power of two is a square as $r\equiv1\pmod4$. The two integers in the Jacobi symbol are coprime since $(r,m)=1$.

The sign discrepancy at $t=j/m$ is
$$
 [b+2v\cos(2\pi t)<0]+[R(2\cos(2\pi t))<0]
   =\sum_{\lambda\in\Lambda}[t<\lambda]\pmod2.
$$
Here $R(X)$ denotes the displayed polynomial of $\xi$. The fixed set $\Lambda$ consists of one irrational $\eta\in(0,1/2)$ and some subset of $\{1/6,1/3,1/2\}$. Indeed the first sign changes at $2\cos(2\pi\eta)=-b/v$, the trace of $\alpha/\beta$ or $-(\alpha/\beta)^s$, a nontorsion point of the unit circle. A tail is the sum of a prefix and the full interval. All rational endpoints avoid these unit embeddings for $m>3$. The Hilbert product formula for $(B/R,E_r)$ now gives the necessary condition
$$
 \sum_{\lambda\in\Lambda}
 \sum_{1\le j<\lambda m,\ (j,m)=1} \lfloor rj/m\rfloor
       \equiv\rho J_r(p)\pmod2. \tag{1}
$$

## 2. Reversing a floor sum

Put $L_\lambda(h)=\lfloor\lambda h\rfloor$, and define
$$
 F_r(h)=\sum_{\lambda\in\Lambda}\sum_{k=1}^{L_\lambda(r)}
              \lfloor hk/r\rfloor \pmod2.
$$
On odd integers $h$ this bit depends only on $h\bmod r$ since the lift is unique modulo $2r$. For positive $h$ with $r\nmid h$, counting below the line gives
$$
 \sum_{j=1}^{L_\lambda(h)}\lfloor rj/h\rfloor
 =L_\lambda(r)L_\lambda(h)-\sum_{k=1}^{L_\lambda(r)}\lfloor hk/r\rfloor. \tag{2}
$$
Inclusive cutoffs also work when $\lambda h$ is integral. For the unit sum at level $m$ such endpoints are excluded automatically. Write $\mathcal T=\{D/e:e\mid\operatorname{rad}(D)\}$. Inclusion-exclusion in (1) uses the levels $tp,t$ for $t\in\mathcal T$, with every sign positive modulo two. Splitting the exceptional primes into finitely many classes according to the bits $L_\lambda(tp)\bmod2$, (1) and (2) give within each class
$$
 \sum_{t\in\mathcal T} F_r(tp)+\rho J_r(p)=C_r, \tag{3}
$$
where $C_r$ is independent of $p$ within the class. Explicitly, with $\beta(t,\lambda)$ the chosen bit of $L_\lambda(tp)$,
$$
 C_r=\sum_{t\in\mathcal T}F_r(t)+\sum_{t\in\mathcal T,\lambda\in\Lambda}
 L_\lambda(r)\big(L_\lambda(t)+\beta(t,\lambda)\big)\pmod2.
$$
There are at most $2^{|\mathcal T||\Lambda|}$ classes, independent of the test primes and of $X$.

The bit $J_r(p)$ likewise depends only on $p\bmod r$. Indeed $\Phi_{Dp}(2)=\Phi_D(2^p)/\Phi_D(2)$ and this denominator of the Jacobi symbol has fixed residue modulo four for all odd primes $p\nmid D$, since $2^p\equiv0\pmod4$ and $\Phi_D(2)$ is odd. Quadratic reciprocity therefore gives
$$
 (-1)^{J_r(p)}=\sigma_D
 \left(\frac{\Phi_D(2^p)\Phi_D(2)}{2^r-1}\right), \tag{4}
$$
with fixed $\sigma_D\in\{1,-1\}$. The right side defines the bit on all nonzero residues modulo $r$ since $r\nmid D$ and $2^r\equiv1\bmod(2^r-1)$.

## 3. Prime indices and their dyadic multiples

Here $D=1$. Under $p\mapsto-p$ in nonzero residues modulo $r$, the bit $F_r(p)$ changes by $\sum_\lambda L_\lambda(r)$ modulo two. This follows from $\lfloor-x\rfloor=-1-\lfloor x\rfloor$ off the integers. The bit $J_r(p)$ changes by one because
$$
 2^{-p}-1=-2^{-p}(2^p-1)\pmod{2^r-1}
$$
and the Jacobi symbols of $-1,2$ modulo $2^r-1$ are $-1,+1$. Hence if
$$
 \sum_{\lambda\in\Lambda}L_\lambda(r)+\rho\equiv1\pmod2, \tag{5}
$$
condition (3) retains just one member of each opposite pair. The rational endpoints contribute even integers for $r\equiv1\pmod{12}$. By Vinogradov's equidistribution theorem for $\eta r/2$ along primes, restricted to this progression, the number of such test primes $r\le Y$ is asymptotic to $Y/(8\log Y)$. The progression restriction follows from additive character orthogonality since adding a rational to a nonzero integer multiple of $\eta/2$ leaves an irrational frequency.

For explicit sieve bookkeeping let $A$ be one class of exceptional primes up to $X$ and $T=|A|$. For each such test prime $r\le Y$, at most $(r+1)/2$ residue classes meet $A$, including the possible zero from $p=r$. Orthogonality and Cauchy-Schwarz give
$$
 \sum_{u=1}^{r-1}\left|\sum_{p\in A} e^{2\pi iup/r}\right|^2
 \ge \frac{r-1}{r+1}T^2.
$$
Sum over the tests. By the classical additive large sieve the sum is at most $(\lfloor X\rfloor+Y^2)T$, since these reduced fractions are $Y^{-2}$ separated modulo one. Taking $Y=\sqrt X$ gives the first bound upon summing over the bounded number of classes. This is an asymptotic bound. No explicit onset for (5) is asserted.

## 4. Fixed odd cofactors

For arbitrary fixed $D$, we find many pairs of test residues where the two values on the left of (3) differ. Put
$$
 Z(c)=\sum_{t\in\mathcal T} L_\eta(tc)\pmod2
     =\#\{1\le j\le \eta Dc:(j,D)=1\}\pmod2.
$$
There exist arbitrarily many disjoint pairs of positive integers $c,c'\equiv1\pmod{12}$ with $Z(c)\ne Z(c')$. Indeed the count as a function of its upper endpoint has parity periodic of period $2D$, changing at 1. The endpoints $\eta Dc$ with $c\equiv1\pmod{12}$ are dense modulo $2D$ by irrationality. For the rational $\lambda$ the parities of $L_\lambda(tc)$ and $L_\lambda(tc')$ agree for each $t$.

Fix one such pair. For primes $r\equiv1\pmod{12}$ sufficiently large, compare the left side of (3) at $c,c'$ in place of $p$, using (4) to define $J_r$ there. For $h=tc$ or $tc'$ the bit
$$
 \sum_{\lambda\in\Lambda}\sum_{j=1}^{L_\lambda(h)}\lfloor rj/h\rfloor\pmod2
$$
depends only on $r\bmod 2h$. Thus by (2) the difference of the first terms of (3) at the odd lifts $c,c'$ is $L_\eta(r)$ plus a bit depending only on $r\bmod 12Dcc'$. The Jacobi symbol in (4) evaluated at $c$ is likewise constant on each such progression. Indeed $\Phi_D(2^c)$ and $\Phi_D(2)$ both divide $2^{Dc}-1$ individually, and $2^r-1$ has fixed residue modulo each when $r$ is fixed modulo $Dc$. Reciprocity applied to each thus gives a fixed bit. The same statement holds for $c'$.

On **each** reduced progression modulo $12Dcc'$ lying above $1\bmod12$, the left side of (3) differs between $c,c'$ for one parity of $L_\eta(r)$. Vinogradov and the prime number theorem in fixed progressions therefore give relative density $1/8$ among all primes for the set of tests distinguishing this pair. This density is independent of the chosen pair. Even one pair gives relative density zero for exceptional primes. For each class in (3), at least one nonzero residue is excluded at each of these tests. The Chinese remainder theorem and the prime number theorem in fixed progressions give an upper relative density of at most $\prod_r(1-1/(r-1))$ for every finite set of such tests. The reciprocal sum diverges, so these products can be made arbitrarily small.

## 5. Saving every fixed power of the logarithm

Choose a fixed integer $k$ with $1+k/8>A$ and take $k$ disjoint pairs as above. Discard tests up to a fixed cutoff exceeding all $2k$ representatives, $D$, and $2k+2$. At every remaining prime $r\equiv1\pmod{12}$, let $b_r$ count the pairs distinguished by (3), and put $b_r=0$ at all other primes. Since the representatives are distinct modulo $r$, the test excludes at least $b_r$ nonzero classes for each class of exceptional primes in (3). By Section 4,
$$
 \sum_{r\le z} b_r=(k/8+o(1))\pi(z),
$$
where $r$ ranges over primes. No independence among pairs is required.

Let $Y=\sqrt X$. Keep one class of exceptional primes $\mathcal A$ from (3), restricting to $Y<p\le X$. At every prime $r\le Y$ the set avoids zero and at least $b_r$ more residues. Put $\nu_r=1+b_r$. For each $r$ choose $\nu_r$ omitted residues $\Omega_r$ and define
$$
 g_r(x)=1-\frac r{\nu_r}[x\bmod r\in\Omega_r].
$$
This function is one on $\mathcal A$, has mean zero modulo $r$ and mean square $(r-\nu_r)/\nu_r$. For squarefree $d\le Y$, the product $g_d=\prod_{r\mid d}g_r$ (using the local functions on the right) has normalized additive Fourier coefficients supported on frequencies coprime to $d$ by the Chinese remainder theorem. Their squared magnitudes sum by Parseval to $\prod_{r\mid d}(r-\nu_r)/\nu_r$. This includes the empty product $g_1=1$. Expanding $\sum_{p\in\mathcal A}g_d(p)=|\mathcal A|$ and using Cauchy-Schwarz, then summing over $d$ and using the additive large sieve as before, yields
$$
 |\mathcal A|\sum_{d\le Y}\mu^2(d)\prod_{r\mid d}\frac{\nu_r}{r-\nu_r}
     \le \lfloor X\rfloor+Y^2.
$$

To bound the sum below, set $z=Y^{1/(4k+4)}$. The unrestricted sum over all squarefree products of primes at most $z$ is
$$
 W=\prod_{r\le z}(1-\nu_r/r)^{-1}.
$$
Normalize its summands to probabilities. Each prime $r$ is included with probability $\nu_r/r$, so the mean of $\log d$ is at most $(k+1)\sum_{r\le z}(\log r)/r=(k+1+o(1))\log z$ by the prime number theorem. Thus at least half of $W$ comes from $d\le Y$ by Markov's inequality for large $Y$. Finally
$$
 \log W\ge\sum_{r\le z}\frac1r+\sum_{r\le z}\frac{b_r}r
       =(1+k/8+o(1))\log\log z
$$
by partial summation. This proves the claimed bound after allowing for the finitely many classes and the discarded primes up to $Y$.

## Reproducible checks

Run `python3 check.py` with Python 3.10 or later. The script verifies (1) with the Jacobi bit at $B$ added back for general norms, (2) after inclusion-exclusion, and the opposite-class rule. It computes $\lfloor h\eta\rfloor$ exactly by counting sign changes of $\sin(2\pi j\eta)$ for $1\le j\le h$ with an integer recurrence, then halving the count and rounding down. Since $0<2\eta<1$, each step crosses at most one multiple of $\pi$. The script also checks that the residue-pair comparison in Section 4 changes exactly when the irrational cutoff parity flips within one progression. The checks do not prove the infinite distribution or sieve estimates.

## Sources and checks

See the [separate review](../review/sieve.md), [check log](checks.txt) and the [earlier approach for a fixed prime set](../fourier/smooth.md). Standard analytic inputs include Vinogradov’s theorem on the uniform distribution of irrational multiples of primes, the prime number theorem in fixed arithmetic progressions, and the additive large sieve. For background see H. Davenport, *Multiplicative Number Theory*, 3rd edition revised by H. L. Montgomery, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53.
