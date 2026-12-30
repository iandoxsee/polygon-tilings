# What a finite interval and square sieve can miss

**Proof draft.** Write $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$, $V_j=\alpha^j+\beta^j$ with roots of $X^2-PX+Q$. For $n\ge3$ put
$$
 D_{n,j}=P^2-Q(2+\zeta_n^j+\zeta_n^{-j}),\qquad
 C_n=\Phi_n(\alpha,\beta)=\prod_{j\in(\mathbb Z/n)^\times/\{\pm1\}}D_{n,j}.
$$
This factorization pairs opposite roots of unity. A witness is a prime outside $\Delta=P^2-4Q$ first dividing $U$ at the required index with odd valuation.

One can force all the real signs and a prescribed collection of local square classes of **every individual factor** to agree with a global square, yet force an actual witness. Even all the primes of $PQ\Delta$ can be included. We treat the untwisted square test. The [earlier fixed-list construction](finite-tests.md) addresses a different phenomenon, a returning prime with a negative twist.

![The gap between two consecutive squares detects what the local tests miss.](local-limits.svg)

## 1. One fixed sequence and infinitely many indices

For any finite set of rational primes $S$, take any multiple $M>0$ of $6\prod_{\ell\in S}\ell$ and put
$$
                        P=98M^2-1,\qquad Q=64M^2.
$$
The coefficients are coprime. Both roots are positive and the larger exceeds $Q$ since the polynomial is negative at $Q$. For **every** $n\ge3$ all factors $D_{n,j}$ are totally positive and square in every completion above $S$. Indeed $D_{n,j}\equiv P^2$ modulo every odd prime in $S$ and modulo eight at two. The square lifting works also at ramified places since the 2-adic error has valuation greater than twice the valuation of 2.

For **every** $n=2^a$ with $a\ge3$, $C_n$ is also a local square at every prime dividing $PQ\Delta$. Nevertheless there is always a witness.

To see the extra local assertion put $A=8M$. Every odd prime of $P\Delta$ sees 2 as a square because
$$
 P=2(7M)^2-1,\qquad P\pm2A=2(9M)^2-(8M\mp1)^2.
$$
No prime of $9M$ divides $8M\mp1$ since $3\mid M$. With $k=n/4$ we have $C_n=V_{2k}$. At primes of $P$ this is $2(-Q)^k$ on reduction. Here $k$ is even. At odd primes of $\Delta$ the reduction is $2(P/2)^{2k}$. At primes dividing $Q$ each individual factor works as above.

The missing information is the spacing of consecutive integer squares. We have
$$
 (V_k-1)^2<V_k^2-2Q^k=V_{2k}<V_k^2
$$
since $V_k>Q^k$ and both are integers. This odd nonsquare has an odd prime divisor of odd valuation. That divisor cannot divide $Q\Delta$, by the reductions just given. The reduced root ratio has $2k$th power $-1$, hence order $4k=n$ since $n$ is a power of two. Finally $U_n=U_{2k}V_{2k}$, so the valuation transfers without change. This illustrates the use of a global integer bound alongside the sieve.

## 2. Any finite list of indices, with either root type

Fix a nonempty finite set $T$ of indices $n\ge3$ and a finite set of primes $S$. Let $N=\max T$. Choose any nonempty open interval inside either of the following ranges for $P/A$, with $Q=A^2$.
$$
               (2,\infty),\qquad (2\cos(\pi/N),2).
$$
There are infinitely many coprime positive pairs $P,Q$ with $P/A$ in the chosen interval for which, simultaneously for every $n\in T$,

* each $D_{n,j}$ is totally positive and square in **every** completion above $S$ and above every prime of $PQ\Delta$,
* $C_n$ is a local square at all those rational primes,
* there is a prime $\ell_n$ outside this set first dividing $U$ at $n$, to valuation exactly one.

The root ratio is nontorsion. For the complex case write $P/A=2\cos\theta$. Then $0<\theta<\pi/N$, so all traces give positive factors. A torsion ratio would make $P/A$ a rational algebraic integer strictly between 1 and 2. For the real case positivity and nontorsion follow from $P/A>2$.

All $U_j,V_j$ for $j\ge1$ can additionally be made congruent to one at the primes of $S$ to any preassigned precision, simultaneously for all $j$. To require positive signs of both sequences through any chosen finite depth $B$, in the complex case choose the interval still closer to 2 so $\theta<\pi/(2B)$.

### Putting the witnesses outside the sieve

Choose $L$ divisible by eight, every $2n$ with $n\in T$, and the prescribed powers of primes in $S$. Require $P\equiv1$ and $A\equiv0\bmod L$. This gives the sequence congruences by recurrence.

For each $n$ choose a distinct prime $\ell_n\nmid L$ congruent to one modulo $2n$, by Dirichlet's theorem. Require $A\equiv1\bmod\ell_n^2$ and first choose $P\equiv t+t^{-1}\bmod\ell_n$ with $t$ of order $2n$. The reduced root ratio $t^2$ has order $n$ and the roots are distinct. The polynomial $U_n(P,1)$ has a simple zero there. Indeed the substitution $P=t+t^{-1}$ has nonzero derivative, and $(t^n-t^{-n})/(t-t^{-1})$ has a simple zero since $\ell_n\nmid 2n$. Exclude the one bad lift modulo $\ell_n^2$. The other lifts give valuation one. Since $n>2$, the residues of $P,P\pm2A$ at $\ell_n$ are all nonzero.

### Keeping all coefficient primes under control

Combine the progressions by CRT into classes for $P,A$ modulo $B=L\prod_{n\in T}\ell_n^2$. We require the three positive numbers
$$
                  P,\qquad P+2A,\qquad \epsilon(P-2A)
$$
to be prime, where $\epsilon$ is the sign of $P-2A$. This follows from the finite-complexity linear forms theorem of Green, Tao and Ziegler. Indeed on the two free progression variables the linear parts are pairwise nonproportional. At primes dividing $B$ all three values are units by construction. At every other prime the free variables can give $P=1,A=0$ on reduction. For the real condition take a closed box of positive area in the open cone for $(P,A)$ with both coordinates positive, then dilate it. On the corresponding progression variables all forms are positive of order the dilation parameter. Thus the local factors and real volume are positive. This use of the linear forms theorem is only for the three simultaneous primality requirements. If one tests the prescribed set $S$ alone, take $A$ in its progression with no additional primes outside those dividing $L$ by choosing a power of $L$ with exponent divisible by every $\varphi(\ell_n^2)$, then choose $P$ in its progression in the interval.

Primality gives $\gcd(P,A)=1$, since otherwise $P$ divides $P+2A$. At primes over $S$ or divisors of $A$ the lifting argument of §1 works. At the prime $P$, the reduction of $D_{n,j}$ is $-A^2(2+\zeta_n^j+\zeta_n^{-j})$, a nonzero square since $P\equiv1\bmod L$ and $2+\zeta_n^j+\zeta_n^{-j}=(u+u^{-1})^2$ for $u=\zeta_{2n}^j$.

At any prime $r$ dividing $\Delta$ we have $r\equiv\pm1\bmod L$. The reduction is $A^2(2-\zeta_n^j-\zeta_n^{-j})$. The square root $Ai(u-u^{-1})$ on reduction is fixed by Frobenius, which fixes both $i,u$ or inverts both. These roots are nonzero because the reduction of $\zeta_n^j$ has order $n>2$. Hensel lifting proves the assertion at every place. Products then give the rational local-square tests by taking norms.

**Scope.** This excludes a uniform contradiction using only these real signs and these local square tests. The coefficients in §2 depend on the chosen finite list and precision. The result does not exclude a test at a prime selected from the actual $U_n$, a global unit or ideal computation, an integer height bound, or an argument using correlations across unbounded indices.

For the linear forms theorem see Green and Tao, *Linear equations in primes*, Annals of Mathematics 171 (2010), Main Theorem and the finite-complexity corollary, together with the subsequent proofs of the Möbius–nilsequence and inverse Gowers norm inputs by Green–Tao and Green–Tao–Ziegler respectively.

The [audit](audit_local_limits.py) verifies real and complex examples at $31,62,93,124,186$ by exact arithmetic. This is a paper argument, not Lean verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.
