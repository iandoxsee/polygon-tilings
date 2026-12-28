# A growing multiplier and a positive density of indices

**Proof draft.** Retain the hypotheses of the [prime sieve](prime-sieve.md). Fix the sequence and a nonnegative integer $a$. Write $M=2^aD$ with $D$ odd. There exists $\delta>0$ depending only on $P,Q$ such that uniformly for $D\le X^\delta$,
$$
 \#\{p\le X:\ p\text{ prime and }Mp\text{ exceptional}\}
 \ll_{P,Q,a} \frac{D^2}{\varphi(D)}\sqrt X (\log X)^2.
$$
Here an exceptional index lacks a prime outside the discriminant making its first appearance with odd exponent. This extends the [two-test argument](pairs.md). The new inputs are lower bounds for linear forms in logarithms, Vaughan's exponential sum estimate and the Erdős–Turán discrepancy inequality.

**Consequence.** For every sufficiently small fixed $\varepsilon>0$, almost all indices of the form $n\le X$, $v_2(n)=a$, with a prime factor above $X^{1-\varepsilon}$ have a witness. This set of indices has positive natural density $2^{-a-1}\log(1/(1-\varepsilon))$ when the prime cutoff is expressed intrinsically as $n^{1-\varepsilon}$. The exponent available from the proof can be very small. The implied constants and onset may depend on $a$, while the exponent can be chosen independently of $a$. Summing the layers then gives a witness on a set of natural density $\log(1/(1-\varepsilon))$. The bound does not give density one among all indices.

## 1. Even probes

Take $Y=\sqrt X$ and $D>1$, as the case $D=1$ follows from the prime sieve. Discard $p\le2Y$ and $p\mid \Delta U_M$. The latter cost $O_{P,Q,a}(D)$ since $|U_M|$ is nonzero and at most exponential in $M$. The argument excluding norm divisors $l\mid M$ in the prime sieve applies since $p>D+1$. The angle $\eta$ there depends on $P,Q,a$ but **not** on $D$.

Take test primes $Y<r\le 2Y$ with $r\equiv1\pmod{12}$. At the rational endpoints the floors $L_\lambda(r)$ are even. Thus the only class bit needed in (3) of the prime sieve is
$$
 \tau=\sum_{t\in\mathcal T}L_\eta(tp)\pmod2,
 \qquad \mathcal T=\{D/e:e\mid\operatorname{rad}(D)\}.
$$
Fix this bit. At a positive probe $c<r$ the residual of (3), meaning the sum of its two sides modulo two at the residue $p\equiv c\pmod r$, equals
$$
 B_r(c)=(Z(c)+\tau)L_\eta(r)+H_c(r),\qquad
 Z(w)=\sum_{t\in\mathcal T}\lfloor\eta tw\rfloor\pmod2,
$$
where $H_c$ depends only on $r\bmod12Dc$. To see this, substitute (2) in (3) at $tc,t$. The remaining floor sums have denominators $tc$ or $t$, hence period dividing $2Dc$ in $r$ modulo two. The Jacobi term in (4) depends only on $c\bmod r$ because $2^r\equiv1\bmod(2^r-1)$. Its numerator factors $\Phi_D(2^c)$ and $\Phi_D(2)$ each divide $2^{Dc}-1$ and are coprime to $2^r-1$, so reciprocity makes its value periodic in $r$ modulo $12Dc$.

For **even** $c$ we must first use the odd lift $c+r$ in (3). The Jacobi term is unchanged by the preceding observation, using (4) rather than treating $c$ as a prime. The total difference in the floor sums $\sum_t F_r(tc)$ from this change of lift is
$$
 \sum_{t\in\mathcal T} t\cdot\sum_{\lambda\in\Lambda}\sum_{k=1}^{L_\lambda(r)} k,
$$
which is even because $|\mathcal T|$ is even and every $t$ is odd. Equation (2) itself is valid at even $tc$. This verifies the formula for either parity of $c$.

## 2. Distribution inside residue classes

Since $e^{2\pi i\eta}$ is algebraic and not a root of unity, lower bounds for nonzero linear forms in logarithms applied to this number and $-1$ give $\|q\eta\|\gg q^{-\kappa}$ for some fixed $\kappa\ge1$. Indeed one uses the form $q(2\pi i\eta)-2m\pi i$ with $m$ the nearest integer to $q\eta$. Put $\theta=1/(1000(\kappa+1))$ and $\delta=\theta/2$, so $D\le Y^\theta$.

Consider the frequencies
$$
 \alpha=(h\eta+2k)/(24D),\quad
 1\le h\le H=\lfloor Y^{3\theta}\rfloor,\quad 0\le k<12D.
$$
Take a reduced Dirichlet approximation $b/q$ with $q\le\sqrt Y$, $|q\alpha-b|\le 2/\sqrt Y$ and $|\alpha-b/q|\le q^{-2}$. Then $q>Y^{20\theta}$ for large $Y$, since otherwise
$$
 Y^{-23\theta\kappa}\ll \|hq\eta\|\le 48D/\sqrt Y,
$$
which is impossible. Vaughan's estimate for the von Mangoldt sum, followed by partial summation and removal of prime powers, gives
$$
 \left|\sum_{Y<r\le2Y,\ r\text{ prime}} e^{2\pi i r\alpha}\right|
 \ll (Y/\sqrt q+Y^{4/5}+\sqrt{Yq})(\log Y)^5\ll Y^{1-9\theta}.
$$
By additive orthogonality the same bound holds at frequency $h\eta/(24D)$ upon restricting to any one residue class $b$ modulo $12D$.

Write $N_b$ for the number of test primes in this class. Retain classes $b\equiv1\bmod12$ with $N_b\ge c_0 Y/(D\log Y)$ for a sufficiently small absolute $c_0>0$. They account for $\gg Y/\log Y$ test primes by the prime number theorem modulo 12 alone, since at most $D$ classes are involved. For every retained class, Erdős–Turán gives interval count error
$$
 O(N_b/H+Y^{1-9\theta}\log Y)=o(N_b/D)
$$
for the distribution of $\eta r/(24D)$ modulo one.

## 3. Pairing the tests

Within each retained class choose $r,r'$ respectively in boxes
$$
 \eta r\bmod24D\in 12i+(0.1,0.2),\qquad
 \eta r'\bmod24D\in 12j+(1.3,1.4),\qquad 0\le i,j<2D.
$$
Each box has $\gg N_b/D$ members. Set $c=|r'-r|/(12D)$, a positive integer less than both primes. The two floor parities are opposite. Also $Z(-c)=Z(c)$ since $\eta$ is irrational and $|\mathcal T|$ is even. Thus evaluate $Z$ at the signed argument $(r'-r)/(12D)$.

For any integer $w$, $Z(w)$ equals the parity of the number of positive integers prime to $D$ up to the least nonnegative residue of $\lfloor\eta Dw\rfloor$ modulo $2D$. Indeed each term is $\lfloor\lfloor\eta Dw\rfloor/e\rfloor$ for $e\mid\operatorname{rad}(D)$, and changing the integer cutoff by $2D$ preserves its parity. Now use inclusion-exclusion. For the signed argument above the cutoff equals $j-i$ modulo $2D$. As $j$ varies, the parity changes $2\varphi(D)$ times around a full cycle, so at least $\varphi(D)$ values give each bit. Keep those with bit $1-\tau$.

Since $r'-r=\pm12Dc$, the periodic terms agree. Therefore $B_r(c)+B_{r'}(c)=1$ modulo two. One test excludes its residue $c$. Each excluded pair of test and residue arises at most twice since the other prime is obtained by adding or subtracting $12Dc$. If $b_r$ counts the excluded residues, Cauchy-Schwarz over at most $D$ classes yields
$$
 \sum_r b_r\gg \sum_b \frac{\varphi(D)}D N_b^2
 \gg \frac{\varphi(D)}{D^2}\frac{Y^2}{(\log Y)^2}.
$$
For $T>0$ exceptional primes remaining in the chosen class, Parseval and Cauchy-Schwarz give nonzero Fourier energy at denominator $r$ at least $b_r T^2/(r-b_r)$. Summing and applying the additive large sieve bounds the total by $(\lfloor X\rfloor+4Y^2)T$. Since $r\le2Y$, the claimed bound follows after restoring both classes and the discarded primes.

## 4. A positive density of indices

Take $0<\varepsilon\le\delta$. Among $n\le X$ with $v_2(n)=a$ and a prime divisor $p>X^{1-\varepsilon}$, write $n=2^aDp$. The large prime is unique, and $D\le X^\varepsilon$. Summing the bound above, even the crude $D^2/\varphi(D)\le D^2$ gives
$$
 O_{P,Q,a}(X^{1/2+3\varepsilon}(\log X)^2)=o(X)
$$
exceptions. By Mertens' theorem for primes, the number of these indices before excluding failures is
$$
 \sum_{X^{1-\varepsilon}<p\le X}\left(\frac X{2^{a+1}p}+O(1)\right)
 \sim \frac X{2^{a+1}}\log\frac{1}{1-\varepsilon}.
$$
The same asymptotic and zero-density exceptional count hold for the intrinsic cutoff $p>n^{1-\varepsilon}$. Indeed discard $n\le X/\log X$ at cost $o(X)$. Any added prime factor lies between $(X/\log X)^{1-\varepsilon}$ and $X^{1-\varepsilon}$, whose reciprocal prime sum is $o(1)$ by Mertens. This proves the density assertion.

The same $\varepsilon$ works for all $a$. To see this, write $\eta_0$ for the angle at $a=0$. The trace formula for $B$ gives $\eta_a\equiv 1/2\pm2^{a-1}\eta_0\bmod1$ for $a\ge1$. Thus
$$
 \|q\eta_a\|\ge \tfrac12\|q2^a\eta_0\|\gg 2^{-a\kappa}q^{-\kappa}.
$$
We may use the exponent $\kappa$ from $a=0$ throughout, at the cost of constants depending on $a$. Sum the asymptotics for $0\le a<A$ with $A$ fixed. The omitted indices are multiples of $2^A$, of density $2^{-A}$. Letting $A$ tend to infinity proves that the indices with a prime factor above $n^{1-\varepsilon}$ and a witness have natural density $\log(1/(1-\varepsilon))$.

## 5. Square products

Put $\rho=\log(1/(1-\varepsilon))$. Consider the positive integers $|U_1|,\ldots,|U_N|$ as vectors of prime-exponent parities, with multiplication corresponding to addition over $\mathbb F_2$. Their rank is at least $(\rho+o(1))N$. Indeed select the successful indices counted in §4. In any nonempty subset the largest selected index has a witness whose exponent is odd and which divides no earlier term. Hence the product of the subset cannot be a square. This is the same elementary argument as [Stride.product_obstruction](../../lean/FirstPrimes/Stride.lean).

In particular, among all $2^N$ subsets of the first $N$ indices, the proportion whose product of absolute values is square is at most $2^{-\rho N+o(N)}$, by rank-nullity. The argument gives no practical lower bound on the size of $\rho$ and makes no assertion that the exceptional indices themselves are finite.

## References and checks

See [the exact residue comparisons](check_pairs.py) and [their output](pairs.txt), covering both odd and even probes. The finite checks do not verify the analytic estimates.

For background on the analytic inputs see Davenport, *Multiplicative Number Theory*, and Iwaniec and Kowalski, *Analytic Number Theory*. For the finite irrationality exponent see Baker and Wüstholz, *Logarithmic Forms and Diophantine Geometry*. This proof uses no uniform prime number theorem in growing progressions. It does not address positive discriminants, where there is no irrational endpoint.
