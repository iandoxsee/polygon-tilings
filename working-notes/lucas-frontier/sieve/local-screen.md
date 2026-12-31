# When small primes cannot certify a nonsquare

**Research draft.** Ian Doxsee used Astra 6.3 extensively for the mathematics, writing and tests. Independent review and priority checks are pending.

For coprime nonzero integers $P,Q$, let $\alpha,\beta$ be the roots of $X^2-PX+Q$ with ratio of infinite order. Write $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor, $n>1$. The [real-root reduction](square-criterion.md) motivates trying to disprove squareness of $C_n$ by reducing modulo small odd primes. How large must those primes be?

### Two limitations, uniform in the sequence

Write $L=\log\log X$ with natural logs. Fix any $0<c<4$ and put $B=cL/\log L$. For **all but $o(X)$ integers $n\le X$**, the following holds simultaneously for **every multiple $m$ of $n$** and every eligible $P,Q$.

* At every odd prime $\ell\le B$, $C_m$ is a unit square in $\mathbb Q_\ell$.
* Every odd prime of $PQ\Delta$ and **every odd prime dividing $U_j$ or $V_j=\alpha^j+\beta^j$ for $1\le j\le B/2$** gives a unit square as well, regardless of the size of the prime. Here $\Delta=P^2-4Q$.
* If $8\mid Q$, it is also a unit square in $\mathbb Q_2$.

There is also an absolute $c_0>0$ and an infinite set of **prime indices** $r$ at which the small-prime and dyadic conclusions (first and third bullets) hold for $B=c_0\log r$, again at **every multiple** of $r$. In this second assertion $C_m\equiv1\pmod{\ell^k}$ whenever $\ell^k\le B$ and $\ell\nmid Q$, or when $k=1$ and $\ell\le B$.

These statements concern the single rational integer $C_m$. They do not rule out testing separate algebraic factors or using large primes tied to the sequence. They say nothing against detecting negative $C_m$ by its sign. For real roots $C_m>0$ once $m>2$, by pairing inverse roots of unity.

For example, let $P=2^a+1,Q=2^a$ for any $a\ge5$. The [sampling identity](high-digit.md) and [Granville's Theorem 3](https://arxiv.org/abs/1212.6306) for $(3,2)$ give a witness at every $m\ge2$, since $am>6$. Hence $C_m$ really is nonsquare even where all these tests fail. The [earlier examples](local-limits.md) force local squareness of the **individual factors** by choosing coefficients in response to the primes.

![Local squares at index 73](local-screen.svg)

## 1. One index prime can switch off a local test

Suppose $\ell$ is odd and $m$ has **two distinct** prime divisors $> \ell+1$. If $\ell\nmid Q$, let $\gamma=\alpha/\beta$ after reduction in $\mathbb F_{\ell^2}$, allowing the roots to coincide. Its order divides $\ell-1$ or $\ell+1$ by Frobenius. Suppose one prime divisor $r>\ell+1$ of $m$ satisfies
$$
                 r\equiv 1\ \text{or}\ -1 \pmod{\operatorname{ord}(\gamma)}.
$$
Then $C_m$ is a nonzero square modulo $\ell$.

Indeed write $m=tr^a$ with $r\nmid t$, $d=r^{a-1}$. We have $t>2$ and $t$ contains a prime bigger than $\ell+1$. By the cyclotomic order formula, $\Phi_t(\gamma^d)\ne0$ in this field. Its vanishing would require $\operatorname{ord}(\gamma^d)=t/\ell^{v_\ell(t)}>\ell+1$. Thus
$$
 C_m=\beta^{(r-1)d\varphi(t)}
       \frac{\Phi_t(\gamma^{rd})}{\Phi_t(\gamma^d)}
     =\begin{cases}
      (\beta^{r-1})^{d\varphi(t)} &\gamma^r=\gamma,\\
      (\beta^r/\alpha)^{d\varphi(t)} &\gamma^r=\gamma^{-1}.
       \end{cases}
$$
The second equality uses reciprocity of $\Phi_t$. Each base lies in $\mathbb F_\ell^\times$ even when Frobenius exchanges the roots, by the stated congruence in its row. The exponent is even. If $\ell\mid Q$, the reduced roots are $0,P$ and $C_m=P^{\varphi(m)}$ is automatically a nonzero square. Hensel lifting proves the assertion in $\mathbb Q_\ell$.

When $8\mid Q$, pairing inverse primitive roots gives $C_m\equiv P^{\varphi(m)}\equiv1\bmod8$ for $m>2$, proving the dyadic assertion. Thus it suffices to find index primes congruent to $\pm1$ modulo $\ell-1$ and modulo $\ell+1$, with the two choices independent. Requiring one prime to meet both conditions would incur an unnecessary quadratic cost in $\ell$.

## 2. How often the test switches off

We show that almost every $n\le X$ contains at least two distinct primes greater than $B+1$ in the union of the classes $\pm1$ modulo $t$ for each $t=\ell-1,\ell+1$ above. The conclusion then persists under taking multiples. Here are details of the estimates, including the constant 4.

Take
$$
     Y=X^{1/L^3},\qquad Z=\exp(L^2).
$$
For $t\le B+1$ let $\mathcal P_t$ be the indicated primes in $(Z,Y]$, and $\lambda_t=\sum_{p\in\mathcal P_t}1/p$. The Siegel–Walfisz theorem for arithmetic progressions, by partial summation, gives uniformly
$$
 \lambda_t=\frac{b_t}{\varphi(t)}(L-5\log L)+o(1),\qquad
 b_t=\begin{cases}1&t=2,\\2&t>2.\end{cases}
$$
Indeed the moduli are less than $\log Z$ and the integrated error from $Z$ onward is $o(1)$. Since $t$ is even and $\varphi(t)\le t/2$, these means are all at least $(4/c-o(1))\log L$ and at most $2L$ for large $X$.

For clarity, a sieve upper bound sufficient here follows by ordinary inclusion-exclusion. Truncate the upper Bonferroni bound for avoiding all the primes at the least even integer $k\ge100L$. Replacing each count of multiples by its density times $X$ costs at most $(k+1)Y^k=X^{o(1)}$. The difference between the truncated product and the whole product is at most $(2L)^{k+1}/(k+1)!<e^{-10L}$ by the next Bonferroni bound. For exactly one prime divisor from the list, first insist on that prime $p$, then do the same calculation with $X/p$ and the other primes. Summing the floor errors costs at most $(k+1)Y^{k+1}=X^{o(1)}$. The proportion with at most one such divisor is therefore at most
$$
 (1+2\lambda_t)e^{-\lambda_t}+(1+\lambda_t)e^{-10L}+X^{-1+o(1)} .
$$
The first expression decreases for $\lambda_t>1$. A union bound over at most $2B$ moduli gives $o(1)$ since $4/c>1$. This proves the first claim.

**Tests from earlier terms.** Impose the same condition of two prime divisors for *every* modulus $1\le t\le B/2$ and every even modulus through $B$. The same lower bound on the means holds since $\varphi(t)\le B/2$ for these moduli. For moduli 1 and 2 count just one reduced class each, since every odd prime qualifies. The means are then asymptotic to $L$. Require also at least three distinct prime divisors of $n$ above $B+1$, which holds outside a density-zero set by the same inclusion-exclusion with three disjoint reduced classes modulo 5, requiring a divisor from each class in turn.

Now allow the odd test prime $\ell$ to be arbitrarily large. For $\ell\nmid Q$ dividing $U_j$ or $V_j$, the reduced order $t$ divides $2j$, since $U_jV_j=U_{2j}$. Thus $t\le B$ if even and $t\le B/2$ if odd. For odd primes of $P$ or $\Delta$ the order is 2 or 1 respectively. Choose $r>B+1$ congruent to $\pm1\bmod t$ dividing $n$. In the denominator argument of §1 we only need a prime divisor of $m$ bigger than $t$ and distinct from both $r$ and $\ell$. The third large prime ensures this. This proves the second bullet, using the direct calculation for primes dividing $Q$.

## 3. A stronger obstruction at selected prime indices

For an arbitrary integer $B\ge3$, set $H=2\operatorname{lcm}(1,\ldots,B+1)$. Choose a prime $r\equiv1\bmod H$ with $r\ll H^A$ for an absolute $A$ by Linnik's theorem on the least prime in a progression. Then $\log r=O(B)$ by the Chebyshev bound, and $r>B$. For every prime power $\ell^k\le B$,
$$
                  \ell^k(\ell^2-1)\mid H.
$$
Indeed $\ell^k,\ell-1,\ell+1$ occur in the list and the last two have gcd at most two. Every invertible two-by-two matrix modulo $\ell^k$ has order dividing this number. Modulo $\ell$ use the split, nonsplit or repeated-root Jordan form, then lift by taking $\ell$th powers $k-1$ times.

For $m=tr^a$, $r\nmid t$, Möbius inversion gives
$$
 C_m=\prod_{j\mid t}\left(\frac{U_{r^a j}}{U_{r^{a-1} j}}\right)^{\mu(t/j)}.
$$
Each quotient is the $r$th term of the recurrence sampled at stride $r^{a-1}j$. If $\ell\nmid Q$, the sampled companion matrix is invertible. Its $(r-1)$st power is the identity modulo $\ell^k$, so every quotient is 1 modulo $\ell^k$. If $\ell\mid Q$, the sampled first coefficient reduces to a power of the unit $P$ and the second to zero, giving the same conclusion modulo $\ell$. This proves the second claim including pure powers of $r$. The argument does not assert $C_m\equiv1\bmod\ell^k$ at primes of $Q$ with $k>1$.

## Verification

The [integer audit](audit_local_screen.py) uses fast doubling and Möbius inversion with extra precision to handle denominators. It passed 10,220 congruences in §1, including 4,806 nonsplit and 296 repeated-root cases, plus 1,680 in §3. A further 273 tests with primes of earlier terms or of the coefficients and discriminant included the prime 15,790,321. These examples do not test the analytic asymptotic. The proof uses the classical Siegel–Walfisz estimate and Linnik's least prime theorem only in the forms stated above.
