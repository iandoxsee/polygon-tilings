# Every index four times a prime at least five

Proof draft for independent review. Ian Doxsee used Astra 6.3 extensively. The argument uses quadratic Hilbert reciprocity and the odd-prime prefix test. No height estimates or asymptotic threshold enter.

**Proposed theorem.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\pmod4$ and $p\ge5$ prime. Then $U_{4p}$ has a prime divisor of odd valuation outside $P^2-4Q$ that divides no earlier positive term of $U$. Both signs of the discriminant are allowed.

The key is to look at the same cyclotomic factor through two conductors. Squaring the roots makes the second coefficient divisible by four, where the dyadic prefix argument forces the angle very close to an endpoint or a quarter turn. At the original conductor the single unit $1+\zeta+\zeta^{-1}$ has exactly the wrong quadratic character for all those possibilities, even when $p$ itself divides the factor.

![At 28 the middle prefix misses every negative sign of the test unit.](four-prime.svg)

## 1. Where the cutoff can lie

Normalize $P>0$. The ratio of the roots $\alpha,\beta$ is nontorsion since otherwise $P^2/Q$ would be an integer, impossible by coprimality and even $Q$. For complex roots put $x=\arccos(P/(2\sqrt Q))/\pi$.

Assume there is no witness. For complex roots sample every second term. The new parameters are
$$
 P'=P^2-2Q,\qquad Q'=Q^2,\qquad \Delta'=P^2(P^2-4Q).
$$
They are coprime, $P'$ is odd and nonzero, and $4\mid Q'$. The sampled sequence is $U_{2j}/P$ by the root formula. A witness there at $2p$ would give one here at $4p$. Indeed it avoids $P$, and if the original rank is $d$, the sampled rank is $d/\gcd(d,2)=2p$, forcing $d=4p$. Its valuation is unchanged.

The sampled angle in units of $\pi$ is $x'=\min(2x,1-2x)$ after normalizing $P'$ by sign. The [prefix argument](dyadic.md#consequence-for-complex-root-lucas-sequences) for the sampled index $2p$ forces
$$
 \left\lfloor p(1/2-x')\right\rfloor\in\{0,(p-1)/2\}.
$$
This uses just the endpoint conclusion at exponent one, valid also for $p=5$. Failure gives constant sums of the middle-third indicator on the folded prefix, and every proper nonempty prefix is detected by an inverse power of two. Since $1/2-x'=2|x-1/4|$, we obtain
$$
 |4px-p|<2\quad\text{or}\quad
 4px\le1\quad\text{or}\quad 4px\ge2p-1. \tag{1}
$$

## 2. One test at the original conductor

Put $N=4p$, $\zeta=\exp(2\pi i/N)$, $\xi=\zeta+\zeta^{-1}$ and work in $\mathbb Q(\xi)$. Use
$$
 B=P^2-2Q-Q\xi,\qquad R=5-2\xi,\qquad E=1+\xi.
$$
Here $E=E_3$ is a unit since $3\nmid4p$. We give the [comparison](comparison.md) directly so that the boundary prime $p=5$ and real roots are included.

The norm of $B$ is the homogeneous factor $\Phi_{4p}(\alpha,\beta)$ by pairing opposite roots. It is odd since $P$ is odd and $Q$ even. Any odd prime $\ell$ dividing it is prime to $Q$. If $\ell\ne p$ then the reduced root ratio has exact order $4p$ by separability. Thus $\ell$ is outside the discriminant and first occurs at $4p$, with valuation unchanged in $U_{4p}$. The residue of $\xi$ is uniquely specified by $B=0$ and the ring of integers is $\mathbb Z[\xi]$. Hence there is a unique place of $B$ over $\ell$, of degree one. Under failure its valuation is even. At a place over $p$ the reduced $\zeta$ has order four, so $\xi=0$ there and $E$ reduces to **one**. No old-prime assumption is required.

Both $B,R$ are units at two and congruent modulo four. Thus the dyadic symbols of $B/R$ against $E$ are trivial by the [unramified criterion](comparison.md#2-choose-a-reference-to-handle-two). At the odd places of $R$ the unit $E$ reduces to $7/2$, again with unique degree-one places. Their contribution to reciprocity is the Jacobi symbol
$$
 \left(\frac{7/2}{M}\right),\qquad
 M=\operatorname{Norm}(R)=\Phi_{4p}(2)=\frac{4^p+1}{5}.
$$
This symbol is **negative**. Indeed $M\equiv5\pmod8$ and $M\equiv1$ or $2\pmod7$ according as $p\equiv1$ or $2\pmod3$. Thus $(2/M)=-1$ and $(7/M)=(M/7)=1$.

## 3. The real signs contradict the finite contribution

Since $R$ is totally positive, quadratic Hilbert reciprocity now requires an odd number of real places where both $B$ and $E$ are negative. The representatives are odd $j$ with $1\le j<2p$, $j\ne p$. The unit $E$ is negative exactly when $j>4p/3$.

For real roots $B$ is totally positive, including $Q<0$, so this is impossible. For complex roots $B$ is negative exactly at $j<4px$. In the first case of (1) all such odd positions satisfy $j\le p$ because $j<p+2$ and $p$ is odd. The middle position $p$ itself is omitted. In the second case no position occurs. In the last case every position occurs, since equality $4px=2p-1$ is excluded by irrationality. The number of negatives of $E$ in the full set is even. Indeed for $p=6a\pm1$ there are exactly $2a$ odd integers in $(4p/3,2p)$. All three cases contradict reciprocity.

The exception $p=3$ is genuine. For $P=1,Q=2$ one has $U_{12}=45$ and its prime divisors 3 and 5 occur at indices 4 and 6 already.

[Exact arithmetic checks](audit_four_prime.py) cover 9,416 examples, including 227 in which the index prime divides the cyclotomic factor.
