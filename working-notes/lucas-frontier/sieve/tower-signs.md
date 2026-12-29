# One set of primes for every exponent

**Proposed theorem for review.** Fix a coprime nondegenerate Lucas sequence
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j
$$
with integer coefficients and $P^2-4Q<0$. For a relative density-one set of primes $p$, **every** term $U_{p^a}$, $a\ge1$, has a prime outside $P^2-4Q$ first appearing there with odd valuation. The witness prime can depend on $a$. More precisely, the number of primes $p\le X$ failing for **at least one** $a\ge1$ is at most
$$
 \frac{X}{(\log X)^{3/2-o(1)}}.
$$
There is no parity restriction on $P$ or $Q$. The same conclusion holds for the complex-root Lehmer sequences defined below. Moreover for any fixed $B\ge0$ the **same set** of primes can cover
$$
 2^b p^a,\qquad 0\le b\le B,\qquad a\ge1,
$$
with the exceptional bound depending on $B$ and the sequence. We do not let $B$ vary with $p$.

The [exponent-uniform sieve](power-box.md) gives a stronger bound for one prescribed exponent and applies also to real roots. Here a single certificate covers the entire infinite list of powers. [Granville’s question, §7](https://arxiv.org/abs/1212.6306) still asks for every sufficiently large index, including the possible exceptional towers and indices with several prime divisors.

## The idea in one example

Take $P=1,Q=2$. Then $U_7=7$ and $U_{11}=23$. Consider $p=43$, one above a multiple of 7 and one below a multiple of 11. At every step from $p^{a-1}$ to $p^a$, the quotient has Jacobi symbol $+1$ modulo 7 and $-1$ modulo 23. A square would give two plus signs. A negative square would give two minus signs. This proves the claim at all powers of 43 without computing any of those terms.

![The prime 43 preserves the sign modulo 7 and reverses it modulo 23 at every step up the tower.](tower-signs.svg)

The reason the calculation repeats is that multiplication by $p$ preserves the subscript modulo 7 and negates it modulo 11. In the second case the recurrence contributes the same extra minus sign at every step. We use primes $d$ with $|U_d|\equiv3\pmod4$ so the Jacobi symbol can see this minus sign. Complex roots supply many such $d$ because the signs oscillate.

## 1. Why the quotient suffices

Use the [Lehmer normalization](../../../dominoes/lucas-density.md#1-statement). Let $A=(\alpha+\beta)^2$ and $Q=\alpha\beta$ be coprime nonzero integers with $0<A<4Q$, and let $g=\alpha/\beta$ have infinite order. For odd $j$ put $W_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and for even $j$ divide instead by $\alpha^2-\beta^2$. Put $\Delta=A-4Q$. The Lucas case has $A=P^2$. At odd indices the terms agree, and the extra factor $P$ at even indices does not affect the witnesses constructed here.

Take an odd prime $p\nmid A Q\Delta$. At every $a\ge1$ put
$$
 B_a=\frac{W_{p^a}}{W_{p^{a-1}}}
     =\beta^{\varphi(p^a)}\Phi_{p^a}(g).
$$
The quotient is an integer by the geometric sum and symmetry in the two roots, with even total degree. Every prime divisor $\ell$ of $B_a$ is new, avoids $A Q\Delta$, and occurs to the same order in $W_{p^a}$ as in $B_a$. Indeed primes of $Q$ cannot divide the homogeneous polynomial, since just one root then vanishes. At $\ell=p$ the cyclotomic polynomial reduces to a power of $X-1$, excluded by $p\nmid\Delta$. At every other divisor the reduced ratio has exact order $p^a$ by separability. This excludes coincident and opposite roots, makes both normalizing denominators units and gives first appearance at $p^a$. Consequently a failure forces $B_a=\sigma y^2$ with $\sigma\in\{1,-1\}$. For Lucas sequences [Lean checks the precise square criterion](valuations.md) with just $p\nmid\Delta$.

## 2. A test that forgets the exponent

Call a prime $d>3$ usable if $M=|W_d|\equiv3\bmod4$. Then $(M,Q)=1$. For an odd positive integer $j$ congruent to $\eta=\pm1$ modulo $d$,
$$
 W_j\equiv \eta Q^{(j-1)/2}\pmod M. \tag{1}
$$
To see this, work modulo $M$ in the ring of integers of a field containing both roots. Their product is a unit. Since $W_d=0$ there, we have $g^d=1$ and $1+g+\cdots+g^{d-1}=0$. The normalized term
$$
 Q^{-(j-1)/2}W_j=g^{-(j-1)/2}(1+g+\cdots+g^{j-1})
$$
therefore depends only on $j\bmod 2d$. At 1 it equals 1, and at $2d-1$ the sum is $-g^{-1}$ and the prefactor is $g$. This proves (1) for rational integers because the contraction of $(M)$ to the integers is $(M)$. No division by $g-1$ modulo $M$ is required.

Suppose $p\equiv\epsilon=\pm1\bmod d$. The numerator and denominator of $B_a$ are units modulo $M$ by (1), so
$$
 \left(\frac{B_a}{M}\right)
 =\epsilon\left(\frac Q M\right)^{(p-1)/2}. \tag{2}
$$
In fact their exponents of $Q$ differ by $p^{a-1}(p-1)/2$, and $(-1/M)=-1$. The right side is **independent of $a$**. If $B_a=\sigma y^2$, it has to equal $\sigma$.

For Lucas sequences $(Q/M)=1$. Indeed $\alpha^d=\beta^d=U_{d+1}$ modulo $M$ by $\alpha^d=U_d\alpha-Q U_{d-1}$ and the recurrence. Thus $Q^d\equiv U_{d+1}^2\bmod M$ and $d$ is odd. In the example, $43\equiv1\bmod7$ and $43\equiv-1\bmod11$ give opposite answers. In general, any two different answers in (2) certify every exponent. This local calculation works for real roots as well.

**One test can suffice.** At failure the sign is necessarily $\sigma=(\Delta/p)$. Indeed $B_a\equiv\Delta^{\varphi(p^a)/2}\equiv(\Delta/p)\pmod p$ because $\Phi_{p^a}(X,Y)\equiv(X-Y)^{\varphi(p^a)}\bmod p$. For every prime $\ell\mid B_a$ the reduced ratio is a root of $X^2-(A/Q-2)X+1$, so $p^a\mid\ell\pm1$ by Frobenius. Therefore $y^2\equiv1\bmod p$. Any single opposite answer to (2) rules out failure for all exponents. In particular the sign rule alone excludes failure at all powers of an odd prime $p\nmid AQ\Delta$ with $(\Delta/p)=-1$ for **real roots**, where the odd-index quotients are positive. For the density argument we allow either sign to avoid needing a progression restriction from the discriminant.

## 3. Where the usable primes come from

For every sufficiently large prime $d$, $W_d$ is odd. The odd subsequence starts at $W_1=1$, $W_3=A-Q$ and has recurrence coefficients $A-2Q,Q^2$ in the subtractive convention. If $Q$ is even it is constantly one modulo two. If $A$ is even and $Q$ odd, it repeats the pair $1,1$. If both are odd, the only even terms have odd index divisible by 3.

The same recurrence modulo four has a finite state space, so $W_d\bmod4$ is eventually periodic as a function of odd $d$. Choose an even period $L$ that is a multiple of 6. On every reduced class modulo $L$, $W_d\bmod4$ is eventually fixed as 1 or 3. Write $\alpha=\sqrt Q\,e^{i\theta}$, $\beta=\overline\alpha$ with $0<\theta<\pi$. Then
$$
 W_d=Q^{(d-1)/2}\frac{\sin(d\theta)}{\sin\theta}.
$$
Since $\theta/\pi$ is irrational, each sign occurs half the time along primes in each such class by Vinogradov's equidistribution theorem. The progression restriction follows by expanding its indicator in additive characters. Adding a rational frequency to a nonzero integral multiple of $\theta/(2\pi)$ preserves irrationality. Exactly one sign gives $|W_d|\equiv3\bmod4$. Thus the usable primes have relative density $1/2$, and their reciprocal sum diverges.

## 4. Counting entire exceptional towers

Fix a candidate sign $\sigma$ and the class of $p$ modulo four. For each usable $d$, (2) forbids exactly one of $1,-1$ modulo $d$ if **any** $B_a$ is to be a square with that sign. For a finite list of such primes the proportion of primes surviving is at most
$$
 \prod_d\left(1-\frac1{d-1}\right)
$$
in the limit, by the Chinese remainder theorem and the prime number theorem in fixed progressions. The product tends to zero. Taking the union over the four choices proves the density statement. In the Lucas case one can simply require both a usable divisor of $p-1$ and a usable divisor of $p+1$.

For the quantitative version, discard primes $p\le\sqrt X$. For $5\le d\le Y=X^{1/10}$ prime, forbid zero and also the residue above if $d$ is usable. Write $\nu_d$ for the number of forbidden residues, 1 or 2. The large sieve gives an upper bound
$$
 \frac{X+O(X)}{\displaystyle\sum_{m\le\sqrt X}
        \prod_{d\mid m}\frac{\nu_d}{d-\nu_d}}
$$
where the sum uses squarefree products of these primes and the product is over prime divisors. Indeed, for each $d$, assign value 1 to permitted residues and $-(d-\nu_d)/\nu_d$ to forbidden ones. The function has mean zero and mean square $(d-\nu_d)/\nu_d$. The product over $d\mid m$ has only reduced Fourier frequencies modulo $m$ and is identically 1 on the surviving set. Cauchy–Schwarz and Parseval give the corresponding lower bound on the sum of squared exponential sums of survivors at those frequencies. Sum over $m$ and apply the additive large sieve with spacing at least $1/X$.

Without truncation the denominator is $\prod_d(1-\nu_d/d)^{-1}=(\log X)^{3/2+o(1)}$ by partial summation and §3. With weights normalized to total mass one, the mean of $\log m$ is $\sum_d \nu_d\log(d)/d\le (2+o(1))\log Y$ by the prime number theorem. Markov's inequality therefore retains more than half the mass at $m\le\sqrt X$. This proves the stated estimate.

## 5. Every fixed power of two as a multiplier

For $b\ge1$ put $k=2^{b-1}$. Take the new roots
$$
 \alpha'=i\alpha^k,\qquad \beta'=-i\beta^k .
$$
Their product is $Q'=Q^k$, the squared sum is $A'=2Q^k-(\alpha^{2k}+\beta^{2k})$, and the new ratio is $-g^k$. The trace in parentheses is integral by the recurrence with coefficients $A-2Q,Q^2$. Modulo $Q$ it is $A^k$, so the new coefficients are coprime. We have $0<A'<4Q'$ because the old roots are conjugates of modulus $\sqrt Q$ and $g$ is nontorsion. The new ratio remains nontorsion.

Apply the theorem to this sequence. For $p>3$, a witness $\ell$ from §1 gives $-g^k$ exact order $p^a$ after reduction. Here $\ell\ne2$ since at 2 a nonzero reduced ratio has order at most 3, being a root of a quadratic over the prime field. Thus $g^k$ has order $2p^a$ and $g$ has order $2^b p^a$. This proves first appearance and excludes the original discriminant. The exact valuation transfers by
$$
 W'_{p^a}=i^{p^a-1}
 \frac{\alpha^{kp^a}+\beta^{kp^a}}{\alpha^k+\beta^k}.
$$
At a prime over $\ell$ the denominator and the complementary factor $\alpha^{kp^a}-\beta^{kp^a}$ are units by the order calculation. Both original normalizing denominators are units too. Thus the two rational terms have identical valuations, dividing out the same ramification index if necessary. Taking a finite union of exceptional sets proves the assertion.

## Scope and checks

Vinogradov’s theorem and the additive large sieve are classical inputs. See H. Davenport, *Multiplicative Number Theory*, third edition revised by H. L. Montgomery, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53. The [earlier fixed-multiplier argument](prime-sieve.md) uses the same equidistribution principle. Here the two residues in (1) control a whole tower.

Run [the local audit](tower-signs.py) with Python 3.10+ and SymPy using `python3 -B tower-signs.py`. It checks 65,094 Lucas signs and 14,876 Lehmer identities by integer recurrence, including 1,840 cases requiring the correction in (2). It also checks 1,760 even-index transfers modulo 1,000,000,007. These computations check the local formulas. The density proof is on paper. The argument does not prove there are only finitely many exceptional towers, and the supply of usable primes in §3 uses the complex-root assumption.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and exposition. Independent external review and a priority assessment are pending.
