# Choosing the discriminant prime as well

This is the analytic step in the [realization argument](realization.md). The argument uses the circle method with two linear prime sums and one quadratic prime sum. A fourth moment bound suffices for the quadratic sum, so the only prime exponential sum estimate needed is linear. All the moduli in the statement are fixed before taking the large parameter to infinity.

**Lemma.** Let $q$ be an odd prime, let $h$ be a fixed odd positive integer prime to $q$ and set $M=4q$. Fix $R$ coprime to $M$ with $8hR-1$ prime to $q$. For any nonempty open interval $I\subset(0,\pi/2)$ there are arbitrarily large primes $P,r,t$ with

$$
 P\equiv1\pmod M,\quad r\equiv R\pmod M,\quad
 P^2+t=8hr,\qquad \arccos\!\left(\frac{P}{\sqrt{8hr}}\right)\in I .
$$

## Analytic inputs

Write $\mathrm e(z)=\exp(2\pi i z)$ and $\Lambda$ for the von Mangoldt function. We use the following classical estimates in the displayed forms.

* Siegel–Walfisz. For fixed $A,B>0$, $d\le(\log Y)^B$ and $(a,d)=1$,
$$
 \sum_{\substack{n\le Y\\n\equiv a\bmod d}}\Lambda(n)
 = Y/\varphi(d)+O_{A,B}(Y(\log Y)^{-A}).
$$
* Vaughan's estimate. For $1\le d\le Y$, $(a,d)=1$ and $|\alpha-a/d|\le d^{-2}$,
$$
 \sum_{n\le Y}\Lambda(n)\mathrm e(\alpha n)
 \ll (Yd^{-1/2}+Y^{4/5}+(Yd)^{1/2})(\log(2Y))^4.
$$

For textbook treatments see H. Davenport, *Multiplicative Number Theory*, 3rd edition, revised by H. L. Montgomery, Springer, 2000, and R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd edition, Cambridge University Press, 1997, chapter 3. In both estimates we can restrict to primes and use logarithmic weights at a cost $O(\sqrt Y\log^2(2Y))$ by counting higher powers.

## Counting the triples

Choose closed intervals $J,K$ of positive length inside the positive real axis such that for $x\in J,y\in K$ we have $8hy>x^2$ and $\arccos(x/\sqrt{8hy})\in I$. This is possible by continuity at any positive point giving an interior angle. Choose a positive compact interval $L$ containing every $8hy-x^2$ in its interior. With $X$ large, sum over $P\in\sqrt X J$, $r\in XK$, $t\in XL$, imposing the two progression conditions. Let $S_1(\alpha), S_2(\alpha), S_3(\alpha)$ be the three exponential sums with phases $\alpha P^2,-8h\alpha r,\alpha t$ respectively, weighting each prime by its logarithm. The integral of their product over the unit circle counts the desired triples with positive weights.

Put $Z=(\log X)^{100}$. Major arcs are $|\alpha-a/d|\le Z/X$ around reduced fractions with $d\le Z$, taken modulo one. They are disjoint for large $X$. On the complement, Dirichlet approximation with bound $\lceil X/Z\rceil$ gives a reduced denominator $Z<d\le\lceil X/Z\rceil$ and $|\alpha-a/d|\le d^{-2}$. Vaughan's estimate at the two endpoints of $XL$ gives $\sup_{\rm minor}|S_3|\ll X(\log X)^{-40}$. In particular $t$ has no progression constraint in this step.

By orthogonality $\|S_2\|_2,\|S_3\|_2\ll\sqrt X\log X$. Also $\|S_1\|_4^4\ll X\log^7 X$, by bounding the number of representations of a sum of two squares by $4\tau(n)$ and using $\sum_{n\le Y}\tau(n)^2\ll Y\log^3(2Y)$ (bound $\tau^2$ by the fourfold divisor function). Hölder with exponents $4,2,4$ and $\|S_3\|_{4,\rm minor}\le(\sup_{\rm minor}|S_3|\,\|S_3\|_2)^{1/2}$ makes the minor arcs $o(X^{3/2})$.

For $\alpha=a/d+\eta$ on the major arcs, let $C_1,C_2,C_3$ be the averages of $\mathrm e(aP^2/d),\mathrm e(-8har/d),\mathrm e(at/d)$ over reduced residues modulo $\operatorname{lcm}(M,d)$ subject to the specified congruences for $P,r$ and with no restriction for $t$. Siegel–Walfisz applied to these classes and partial summation replace the sums by

$$
 \frac{\sqrt X C_1}{\varphi(M)}\int_J \mathrm e(\eta Xx^2)\,dx,\qquad
 \frac{X C_2}{\varphi(M)}\int_K \mathrm e(-8h\eta Xy)\,dy,\qquad
 X C_3\int_L \mathrm e(\eta Xz)\,dz.
$$

Each error is bounded by its scale $\sqrt X$ or $X$ times $(\log X)^{-A}$ for any fixed $A$. Indeed the modulus is at most $MZ$ even for the sum of length comparable to $\sqrt X$, and the number of classes and phase variations are bounded by fixed powers of $\log X$. Primes dividing the modulus are smaller than the interval endpoints for large $X$. The total arc length is $O(Z^3/X)$, so choosing $A$ large gives integrated error $o(X^{3/2})$.

After rescaling by $\eta X$, the integral of the three continuous factors tends to $|J|\,|K|$ by Fourier inversion, because $8hy-x^2$ lies inside $L$. The two linear integrals alone give absolute decay $O((1+|\eta X|)^{-2})$. The series of coefficients $\sum_d\sum_{a\bmod d}^* C_1 C_2 C_3$ converges absolutely. In fact $C_3=\mu(d)/\varphi(d)$, so only squarefree denominators matter. At every prime $\ell\nmid 2hq$ the second factor is $-1/(\ell-1)$ while the first is $O(\ell^{-1/2})$ by the quadratic Gauss sum. Chinese remaindering gives multiplicativity also for the absolute majorants, with the sum over nonzero $a$ bounded by $O(\ell^{-3/2})$ at these primes.

The factor at each prime $\ell$ is $\ell$ times the probability of $P^2+t=8hr\bmod\ell$ on the specified reduced residue classes, by character orthogonality. At $\ell\mid2hq$ this is $\ell/(\ell-1)$ since $8hr-P^2$ is always a unit. Elsewhere it is $\ell(\ell-2)/(\ell-1)^2$, since precisely one of the $\ell-1$ possible values of $r$ makes $t$ vanish for a given $P$. The product is positive. The weighted count is therefore asymptotic to $X^{3/2}|J||K|$ times this product divided by $\varphi(M)^2$. This proves the lemma.

## Application to the Lucas coefficients

Let $h>1$ be odd squarefree, $e=\pm1$, $q$ a prime with $2h\mid q-e$ and $q\equiv3,5\bmod8$ for $e=1,-1$ respectively. Take any odd multiple $C$ of $h$ such that $eq$ is a nonzero square modulo every prime dividing $C$. Apply the lemma with its parameter $h$ replaced by $C$. Write $H=2^b h$ for $b=0$ or 1 and $n=Hq$. Take $\gamma$ of order $H$ in $\mathbb F_q^\times$ for $e=1$ or the norm-one subgroup of $\mathbb F_{q^2}^\times$ for $e=-1$. Thus $\gamma^q=\gamma^e$. Put $u=2+\gamma+\gamma^{-1}\in\mathbb F_q\setminus\{0,4\}$. Choose the reduced class $R$ by

$$
 2CR\equiv u^{-1}\pmod q,\qquad CR\equiv 3+2b\pmod4 .
$$

Then $8CR-1\equiv4/u-1\ne0\bmod q$, as required. The lemma gives $Q=2Cr$ with $Q\equiv P^2/u\bmod q$, $Q\equiv6+4b\bmod8$ and $-\Delta=4Q-P^2=t$ prime. The intervals ensure $P,r,t$ are arbitrarily large, $P$ is smaller than $r,t$, and $\gcd(P,Q)=1$.

We verify the individual character condition [(3)](sqfree.md#2-the-sign-and-the-discriminant) at **every** odd prime dividing $PQ\Delta$. Write $\chi_4(v)=(-1)^{(v-1)/2}$. Quadratic reciprocity gives $(eq/\ell)=\chi_4(\ell)(\ell/q)$ since $(-1/q)=-e$. For $\ell\mid C$ this follows from the square condition on $eq$. At $P$ the result follows from $P\equiv1\bmod4q$. Since $u=(1+\gamma)^2/\gamma$, in the split case $u^{(q-1)/2}=\gamma^{-(q-1)/2}$, and in the nonsplit case it is $\gamma^{-(q+1)/2}$ because $(1+\gamma)^{q-1}=1/\gamma$. Thus $(Q/q)=(u/q)=(-1)^b$. Since $(2/q)=-1$ and $(C/q)=\chi_4(C)$, we get

$$
 (r/q)=(-1)^{b+1}\chi_4(C)=\chi_4(r)
$$

by the choice of $CR\bmod4$. Finally $(\Delta/q)=e$ by the splitting type of the distinct characteristic roots, whose ratio is $\gamma$ or its inverse. Hence $(t/q)=(-1/q)e=-1=\chi_4(t)$ as $t\equiv3\bmod4$.

At these primes $eq$ is consequently a square unit. So is the homogeneous cyclotomic factor $A_n$. At $\ell\mid Q$ it reduces to $P^{\varphi(n)}$. At $t$ it reduces to $(P/2)^{\varphi(n)}$ since the roots coincide and $\Phi_n(1)=1$. At $P$ the ratio of the two roots is $-1$, giving $(-Q)^{\varphi(n)/2}\Phi_n(-1)=(-Q)^{\varphi(n)/2}$. Here $\Phi_n(-1)=1$ since $n$ has at least two distinct odd prime factors and $\varphi(n)/2$ is even. Hensel lifting proves that $A_n/(eq)$ is a square locally at every odd prime dividing $PQ\Delta$. This argument leaves uncontrolled primes elsewhere in $A_n$.

[Scope and verification](dual.md). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and exposition. Draft for independent review.
