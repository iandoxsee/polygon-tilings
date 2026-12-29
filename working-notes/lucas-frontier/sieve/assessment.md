# Independent check of the individual-index argument

See [the individual-index proof](individual.md). I found no gap in the argument for odd levels through 200001 or in the uniform prime-index bound. The stated prime bound can be substantially strengthened by the same large sieve used elsewhere in these notes. This is an internal mathematical check. Neither the argument nor the improvement below has been formalized.

## Arithmetic and computation

* Since $P$ is odd and $Q\equiv2\bmod4$, the two signs of $Q\xi$ agree modulo four. In both cases $B\equiv 5-2\xi$ and both elements are dyadic units. The odd part of the reference symbol works for all positive odd $r$ prime to $m$, including composite $r$. In particular the Jacobi symbol of 2 modulo every nontrivial $2^t-1$ for odd $t$ is $+1$. Multiplicativity applies to the integer identity obtained by clearing the negative exponents in the cyclotomic factorization.
* The norm factors at $m$ and $2m$ give the predicted prefix and suffix, respectively. A prime dividing $Q$ cannot divide either norm. A divisor off the index has ratio of order $n$ and so avoids the discriminant. Because the trace generates the integer ring, a prime over such a divisor supporting $B$ is unique and of residue degree one. Its valuation therefore equals that in the rational norm. This justifies use of ideal valuations in the symbol comparison.
* For $q$ the largest prime factor of $m$, reduction at $q$ leaves a root of exact order $d=m/q^{v_q(m)}$. With $d>1$ the change $r\mapsto r+2d$ preserves the geometric quotient **and** the monomial in the test unit at every prime over $q$. For $d=1$ the reduction is $r$ and the real cyclotomic field is totally ramified at $q$. The product of the sine signs on representatives is the permutation sign on the whole unit group. This follows by lifting representatives to opposite pairs, where exchanging two pairs has even sign. On a cyclic group of even order the generator acts by a cycle of even length. Thus the parity of the exponent of the translating element controls the sign, which is exactly the Legendre bit after reducing to $q$. The possible correction can be absorbed once for all $r$ by complementing the prefix or suffix.
* I compiled odd.cpp as C++17 with assertions, warnings and optimization enabled, ran it to 200001, and obtained an exact match to long.txt. I ran individual_check.py and matched individual_check.txt. The C++ Mersenne recursion remains valid when an intermediate exponent is even, since $2^t-1\equiv3\bmod4$ for every $t\ge2$. The zero remainder is impossible before termination by coprimality. The shift index is at most 63 and the totals and jump numerators use 64-bit arithmetic. The prefix update applies flips before skipping nonunits, which is essential.

## Uniformity over every endpoint

The argument of §3 works with a single sufficiently large $Y$ for all $z\in[0,1/2]$. In the small-denominator case, taking $T=Y/(\log Y)^{45}$ makes the modulus $4q\ll (\log T)^{41}$. Siegel–Walfisz with a fixed saving larger than 42 gives the stated count, with an ineffective absolute threshold. If $a=0$ then $q=1$ in lowest terms and the approximation error gives the required one-sided bound even at $z=0$.

For $q>L^{40}$, $L=\log Y$, the hypothetical $s\le L^{20}$ yields, uniformly for bounded $h$,
$$
 |4hs a-q(4b-ks)|\ll (L^{60}+qL^{20})/Y
 \ll L^{60}/Y+L^{-20}.
$$
This forces equality and $q\mid 4hs$, impossible. The stated Vaughan estimate consequently saves at least a factor $L^6$ uniformly. To replace the logarithmic prime weights by $\log Y$, the total absolute error is bounded by $\pi(Y)\log Y-\sum_{r\le Y,\ r\text{ prime}}\log r=o(Y)$, independently of the frequencies. A simple alternative to the Selberg minorant is
$$
 \tfrac12\big(\sin(2\pi x)+\sin^2(2\pi x)\big)
 \le \mathbf 1_{[0,1/2)}(\{x\}).
$$
It has mean $1/4$ and requires only frequencies 1 and 2.

In §4, the $uk$ term vanishes for every selected even $u$. Negation of $p\bmod r$ changes the reversed sum by $u$ modulo two. The full bit is unchanged for $r\equiv1\bmod4$. The target flips since the Jacobi symbols $\left(\frac{-1}{2^r-1}\right)$ and $\left(\frac{2}{2^r-1}\right)$ are $-1$ and $+1$ respectively. Hence each selected prime omits at least half of the nonzero classes for a fixed tuple and orientation. The floor tuples are right-continuous and there are $O(Y^2)$ of them, including the endpoints. This covers arbitrary dependence of the coefficient pair, index type and endpoint on $p$. Only the orientation and tuple must be common within a class.

## Stronger consequence of the same hypotheses

Write $E(X)$ for the number of primes $p\le X$ for which **some** admissible pair fails at $p$ or $2p$. I obtain
$$
 E(X)\ll \sqrt X\exp\!\big(C\sqrt{\log X\log\log X}\big)
       = X^{1/2+o(1)}.
$$

Use the uniform test-prime count of §3 as stated. For sufficiently large $X$ put
$$
 b=\left\lfloor\sqrt{\log X/\log\log X}\right\rfloor,
 \quad Y=X^{1/(2b)},\quad R=\sqrt X.
$$
Discard $p\le Y$. Fix a realizable tuple and orientation. Its candidate set $A\subset(Y,X]$ of exceptional primes omits at least $(r+1)/2$ of the $r$ classes at each of $M\gg Y/(\log Y)^{100}$ selected test primes $r\le Y$, because zero is absent too.

Use the residue-class large sieve from §5 of the prime sieve with product limit $R$. Every product of $b$ distinct selected primes is squarefree and at most $Y^b=R$. Each factor $\nu_r/(r-\nu_r)$, with $\nu_r=(r+1)/2$, is greater than one. Thus
$$
 |A|\binom{M}{b}\le X+R^2=2X.
$$
This step uses the additive large sieve on the reduced fractions with squarefree denominators, as in that proof. No independence or asymptotic for smooth numbers is needed. Uniformly $M\ge b$ for large $X$, and
$$
 \log\binom{M}{b}\ge b\log(M/b)
 \ge \tfrac12\log X-O(b\log\log X).
$$
Summing over $O(Y^2)$ tuples and orientations contributes $O(\log X/b)$ to the logarithm of the bound. Together these losses are $O(\sqrt{\log X\log\log X})$. Including the discarded primes proves the assertion. The sieve only uses products of $b$ selected primes at a time, so $Y$ can greatly exceed $\log X$.

## Optional refinement of the endpoint estimate

The uniform lower bound in §3 can even be taken to be $cY/\log Y$ for some absolute $c>0$. This refinement is unnecessary for the preceding exceptional-prime bound. The minor-arc calculation is unchanged. In the other case put $\delta=\theta-a/q$, $q\le L^{40}$, and write $e(t)=\exp(2\pi i t)$. For $h=1,2$, Siegel–Walfisz in progressions modulo $4q$ gives
$$
 \sum_{\substack{r\le Y\text{ prime}\\r\equiv1\bmod4}}
 (\log r)e(hr\theta)
 =\frac Y2 A_h\int_0^1 e(hY\delta t)\,dt + o(Y),
$$
where $A_h$ is the average of $e(hab/q)$ over reduced residues $b$ modulo $4q$ with $b\equiv1\bmod4$. Indeed the progression classes have total relative mass $1/2$. Dropping $r\le\sqrt Y$ costs $o(Y)$. Above this cutoff, partial summation of the exponential weight costs at most $O(1+L^{40})$ and there are $O(L^{40})$ classes. Taking an error saving of 100 powers of the logarithm suffices. Primes dividing $4q$ cost $O(\log(4q))$.

Write $q=2^v w$ with $w$ odd. Under CRT the odd component of $A_h$ has absolute value at most $1/\varphi(w)$ by the Ramanujan sum of a frequency coprime to $w$. The component at two vanishes unless $2^v\mid4h$, by summing over the progression $1\bmod4$ in the two-part. Thus for either frequency $|A_h|\le1/10$ for all sufficiently large $q$. The integral has absolute value $\le1/10$ whenever $Y|\delta|\ge 10$. In either regime the elementary degree-two minorant above yields a positive proportion by its Fourier expansion $1/4+\sin(2\pi x)/2-\cos(4\pi x)/4$.

There remains only bounded $q$ and $Y|\delta|<10$. Choose $r\equiv1\bmod4q$ up to $Y/(100q)$. Then $|r\delta|\le1/(10q)$. For $a>0$ the unperturbed fractional part lies between $1/q$ and $1/3$, while for $a=0$ the perturbation is nonnegative. These primes all qualify and form a positive proportion uniformly over the bounded denominators by the prime number theorem in fixed progressions.
