# How much could prime-times-square Pell factors change the density?

**Research draft for independent review.** We bound the density cost of the extra square class without assuming a solution of the ordinary Sylvester–Pell problem. The numerical interval for the **total** density below is conditional. Ian Doxsee used Astra extensively for the mathematics, code and writing.

For a positive width $k$, let $n=k+1$ and consider Stanley's original denominator over the rationals. Let $L_m$ be the primitive Pell factor for $m>2$.

**Proposed bound.** The upper density of parameters divisible by any $m$ for which $qL_m$ is square for some odd prime $q\mid m$ is less than

$$
0.000000172 .
$$

This uses the [Jacobi rank result](paley-rank.md) and the [finite prime sieve](paley-sieve.md). It does not need the Lucas density theorem, the Burgess bound or a conjecture on ordinary squares.

**Conditional corollary.** If 7 and 30 are the only $m>2$ with $L_m$ square, then the irreducibility density $D$ exists and

$$
\frac{29}{35}-\frac{172}{10^9}<D\le\frac{29}{35}.
$$

Thus under this hypothesis the density lies between **82.857125% and 82.857143%**, rounded outwards. The narrower problem of deciding exact equality is open.

~~~text
100,000,000 widths at the level of limiting proportions
       about 82,857,143 avoid the two known obstructions
       fewer than 17.2 per 100 million lost to the extra square class
       zero limiting proportion lost to the overall-sign test
       unknown loss from any further ordinary square indices
~~~

This is a density comparison. It gives no corresponding guarantee for a particular finite sample of 100 million widths.

## 1. From prime powers to one event per prime

Let $\mathcal Q$ consist of the odd primes $q$ for which some index $m$ divisible by $q$ has $qL_m$ square. Write $Q=2^{32}$. The finite prime sieve gives $q>Q$ for $q\in\mathcal Q$, since $Q$ itself is composite. The rank result gives $q\equiv1\bmod8$ and $m=h_q q^b$, $b\ge1$, where $h_q$ is the first positive index with $q\mid P_{h_q}$ for Pell numbers $P_0=0,P_1=1,P_{j+2}=2P_{j+1}+P_j$. Every earlier positive term is a nonzero square modulo $q$. Every parameter affected by this prime is a multiple of $q h_q$. A union bound thus costs at most

$$
\sum_{q\in\mathcal Q}\frac{1}{q h_q}.
$$

This bound holds for every initial interval in the parameter $n$ because the count of multiples through $N$ is at most $N/(q h_q)$. There is no sum over exponents.

## 2. Two competing bounds

**Few permissible residue classes.** Since $q>Q$, its rank is above ten. The Pell terms from 3 through 10 are

$$
5,\ 12,\ 29,\ 70,\ 169,\ 408,\ 985,\ 2378 .
$$

Using $(2/q)=1$ and taking these terms successively forces each prime in $T=\{5,3,29,7,17,197,41\}$ to be a square modulo $q$. For example $408=2^3\cdot3\cdot17$ and $2378=2\cdot29\cdot41$. Quadratic reciprocity makes $q$ a nonzero square modulo each member of $T$. With $q\equiv1\bmod8$ the Chinese remainder theorem gives

$$
M=8\prod_{p\in T}p=3344847240<Q,\qquad
A=\prod_{p\in T}(p-1)/2=1317120,\qquad \delta=A/M.
$$

The number of candidates in $(Q,t]$ is at most $A((t-Q)/M+1)\le\delta t$ for every $t\ge Q$. Choosing a period below the verified cutoff absorbs the endpoint cost.

**Few primes of small rank.** For rank exactly $r$ all these distinct primes divide $P_r<(1+\sqrt2)^r$. Since $(1+\sqrt2)^{25}<Q$, there are at most $r/25$ such primes. This bound does not use any asymptotic estimate.

## 3. Combining the bounds

For any real $H>0$,

$$
\begin{aligned}
B(t)&=\sum_{\substack{q\in\mathcal Q\\q\le t}}\frac1{h_q}\\
&\le\frac{\delta t}{H}
    +\frac1{25}\sum_{1\le r\le H}(1-r/H)
 \le\frac{\delta t}{H}+\frac{H}{50}.
\end{aligned}
$$

The first term charges $1/H$ to every candidate. Only ranks below $H$ need a correction. The last sum is bounded by the integral of the decreasing linear function from 0 to $H$. Taking $H=\sqrt{50\delta t}$ gives $B(t)\le\sqrt{2\delta t/25}$. Integrating the nonnegative terms yields

$$
\sum_{q\in\mathcal Q}\frac{1}{q h_q}
=\int_Q^\infty B(t)\frac{dt}{t^2}
\le 2\sqrt{\frac{2\delta}{25Q}}<\frac{172}{10^9}.
$$

[sign-bound.py](sign-bound.py) checks the integers and strict inequalities using Python 3 and rational arithmetic. It assumes the prime cutoff. It does not replay the sieve.

## 4. Connecting the estimate to the polynomial

A block is good if an odd prime outside its index occurs to odd valuation in $L_m$. At a power of two $m\ge4$, $L_m=2X_{m/2}$ with $X_i=((1+\sqrt2)^i+(1-\sqrt2)^i)/2$. The odd part is 3 at 4 and $4P_{m/4}^2+1$ at larger powers, strictly between consecutive squares. Hence these blocks are good. All other $L_m$ are odd. Only the largest prime of $m$ can divide $L_m$ among its odd index primes, by the [order argument](sign-density.md#a-restriction-at-the-largest-prime). Thus failures of goodness are covered by ordinary squares and the extra class just bounded.

Parameters avoiding every failure have transitive branch choices by the [block lemma](stanley-density.md#2-adding-a-block). The [overall sign](sign-density.md) changes the outcome on a set of density zero. Consequently **even without the ordinary square conjecture**, the lower density of irreducibility is at least the lower density of parameters avoiding every ordinary square index, minus $172/10^9$. We lack a comparable numerical estimate for this latter avoidance density without further input.

Under the stated ordinary square hypothesis the avoidance density is $29/35$. No multiple of 7 or 30 is irreducible by the invariant block parity. To see that the full density exists under this hypothesis, truncate the branch test at scores $\operatorname{lcm}(2,m)\le Y$. This test depends only on which of the finitely many orders divide $n$, so is periodic. For $Y\ge30$ disagreement with the branch test on all orders requires a larger exceptional block, by appending good blocks in score order. Using score truncation, a missed order must exceed $Y/2$. The sum of reciprocals of all possible extra indices is finite since

$$
\sum_{q\in\mathcal Q}\sum_{b\ge1}\frac1{h_q q^b}
=\sum_{q\in\mathcal Q}\frac1{h_q(q-1)}
\le 2\sum_{q\in\mathcal Q}\frac1{q h_q}.
$$

Its tail tends to zero, proving convergence of the periodic approximation. This proves the conditional corollary independently of the more general [large exceptional divisor estimate](pell-tail.md).
