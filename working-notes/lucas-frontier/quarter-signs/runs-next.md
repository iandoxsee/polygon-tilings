# Consecutive runs, with the coefficients chosen afterwards

**Proof draft.** The input is [All supports, §§1–7 at 83fa553](https://github.com/iandoxsee/polygon-tilings/blob/83fa55397234fdc65609a25753b05e12269300e3/working-notes/lucas-frontier/sieve/all-supports.md). Its existing exponent $1/1000$ gives the run statement below with that exponent immediately by a union bound. The proposed refinement here replaces its gap selection step and gives $1/220$. The [separate Lean repository](https://github.com/iandoxsee/lucas-primitive-divisors) already proves consecutive tails for several real-root classes. This quantitative density statement covers both signs of the discriminant, without giving a consecutive tail.

## Statement

Fix $A>0$. For $1\le H\le X$ all but
$$
                    O_A\big(XH/(\log X)^{1/220}\big)
$$
integer starts $X<j\le2X$ have the following property simultaneously for **all** coprime nonzero integers $|P|,|Q|\le(\log X)^A$ with nontorsion root ratio. Each of $j,j+1,\ldots,j+H-1$ has a witness in the Lucas sequence $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness first divides at that index, avoids $P^2-4Q$ and occurs to odd order. Thus $H=o((\log X)^{1/220})$ gives density one of starts. One may replace the consecutive shifts by any prescribed $H$ shifts from $[0,X]$.

At each position one may also toggle primes of total product at most $\exp((\tfrac12\log X)^{0.03})$ in its support and give the resulting primes arbitrary positive exponents. For any one fixed sequence, the absolute terms at all **distinct** indices obtained this way are independent modulo squares. Indeed in any finite nonempty product the largest index contributes a witness absent from all earlier terms.

## Refining the gap bound

Use the notation of *All supports* §2 on a scale $Z<R\le Z^2$, with $L=\log Z$, $W=\log L$. In its independent model $\Pr(V_p\ge a)=p^{-a}$. Put
$$
 t_i=L^{0.04}(5/2)^i,\quad J=\lfloor1.03W\rfloor,\qquad
 B_i=\sum_{p\le e^{t_i}}V_p\log p/t_i .
$$
For $0\le i<J$ call $(e^{t_i},e^{t_{i+1}}]$ bin $i$. With probability $1-O(L^{-1/220})$ both
$$
                \sum_{i<J} B_i\le1.13J,\qquad
                \#\{\text{empty bins}\}\le0.45J
$$
hold. Indeed each coefficient of $V_p$ in the sum is at most $D=5/3$ by geometric summation, and the sum of these coefficients weighted by $1/p$ is $J+o(1)$ by Mertens. The geometric moment generating functions and convexity as in §2 bound the first tail by
$$
 \exp\{-J(0.07\cdot1.13-(e^{0.07D}-1)/D)+O(1)\}.
$$
The second uses independent emptiness events of probabilities at most $0.4001$ for sufficiently large $Z$, by Mertens' product formula. Hoeffding gives $\exp(-2J(0.45-0.4001)^2)$. The respective exponents in $W$ exceed $0.00499$ and $0.00512$.

Start at $i=0$ with the valuations through $e^{t_i}$ revealed. Stop if $i>J-7$. When $B_i>8$ reveal one bin and advance by one. Otherwise round $\max(1,B_i/2)$ **up** to the nearest multiple $b$ of $1/200$. Test for no occupied prime in $(e^{t_i},e^{90bt_i}]$. This lies within the next seven bins. Success provides the required gap at $t=bt_i$, since even through $e^t$ the small-prime product is at most $e^{2t}$. The conditional probability of success is at least
$$
                         w_i=\max(0,1-B_i/8)/91.
$$
Indeed the probability is $(1+o(1))/(90b)$ uniformly, $b\le1.005\max(1,B_i/2)$ and $\min(1,2/y)\ge1-y/8$ for $y>0$ by $(y-4)^2\ge0$. On failure reveal whole bins only through the first bin containing a prime of the tested interval with positive valuation, and restart at the following bin. No information beyond that bin is required.

On a failed path each skipped trial position costs a distinct empty bin, namely the preceding bin, apart from at most seven terminal positions. Under the two bounds above the sum of the visited $w_i$ is therefore at least
$$
                         ((1-0.45-1.13/8)J-7)/91.
$$
The expectation of the indicator of continued failure times the exponential of the accumulated weights is at most one by induction, since $(1-w)e^w\le1$. Pad stopped paths with zero weights. Thus the remaining failure probability is at most $\exp(-0.00462W+O(1))$. This avoids conditioning the trial probabilities on the final bounds.

## Transfer and runs

The Bonferroni transfer in *All supports* §2 is unchanged since $0.04+1.03\log(5/2)<0.985$. Its discarded $\Omega>5W$ tail is $O(\exp((1/2-5\log(3/2))W))$ by the same $3/2$ moment. There are only $601J$ possible scales $t=bt_i$ to use in §§3–7. They satisfy $t\ge L^{0.04}$ and $90t\le t_J$ and give exactly the same $Y=e^{30t}$ gap and small-factor bounds. All subsequent scale costs are negligible compared to $L^{-1/220}$, including the union over coefficients. Summation over $Z=T,T^2,T^4,\ldots$ retains the exponent. This gives the cited uniform exceptional-divisor bound (2) with $1/220$.

Apply it with $T=\sqrt X$, coefficient exponent $A+1$ and ambient bound $3X$. Integers $X<n\le3X$ with $\operatorname{rad}(n)\le T$ contribute $O(X^{3/4})$ since $\prod_{p^a\parallel n}p^{\lfloor a/2\rfloor}$ has square at least $n/\operatorname{rad}(n)$, and for $n>X$ one can sum $3X/d^2$ over $d\ge X^{1/4}$. Here only $n>X$ is needed. All other exceptional positions cost $O_A(X/(\log X)^{1/220})$. Sum over shifts. No independence of neighboring indices or extra union over coefficients is needed. The constants give no practical starting point, and a density estimate cannot exclude infinitely many failures.
