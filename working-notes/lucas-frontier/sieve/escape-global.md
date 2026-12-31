# A single late failure forces a whole cyclotomic orbit of quality at least two asymptotically

Research draft for review. Ian Doxsee used Astra 6.3 extensively, with assistance from ChatGPT and Codex. The height inequality below is unconditional. The final all-index application uses an unproved hypothesis, **not** ordinary rational abc.

The [rational radical budget](radical-budget.md) sees all ranks dividing an index $n$. The fraction accounted for by the target rank can be as small as $\varphi(n)/n$. Instead set aside only the small index primes, and use them to specify the target **before** measuring the radical. A single failure then forces a whole orbit of unusually powerful elements over fields of subpower degree.

![Degree before and after keeping only factors divisible by the required prime powers](escape-filter.svg)

## The bound

Take nonzero coprime Lucas coefficients $P,Q$ with roots $\alpha,\beta$ of nontorsion ratio $\gamma=\alpha/\beta$. Either discriminant sign is allowed. Write $h=h(\gamma)=\log\max(|\alpha|,|\beta|)\ge(\log 2)/2$ for absolute logarithmic height. Indeed the roots are algebraic integers with no common prime ideal by coprimality, and the archimedean maxima agree. The lower bound follows from the product for $|Q|\ge2$ and directly for $|Q|=1$.

For a number field $K$ and $x\in K\setminus\{0,1\}$ put
$$
 R_K(x)=\frac1{[K:\mathbb Q]}\sum_{\mathfrak p}\log N\mathfrak p,
$$
summing over finite primes at which either $x$ or $1-x$ fails to be a unit. Let $S_n$ be the product of the rational primes outside the discriminant first dividing $U$ at $n$ to exponent **exactly one**. At a missing odd-valuation witness $S_n=1$.

For $D\mid n$, $n>2$, put $t=n/D$, $K=\mathbb Q(\gamma,\zeta_D)$ and $x_j=\gamma^t/\zeta_D^j$ with $(j,D)=1$. Use the one trivial root for $D=1$. Write $H=t h$, $\theta=\varphi(n)/(t\varphi(D))$ and
$$
 E_n=2\tau(n^2)\log(2n).
$$
Then
$$
 \boxed{\displaystyle
 \underset{j}{\operatorname{avg}}\ R_K(x_j)
 \le \frac{H+\log 2}2+\log(n|Q|)
 +\frac{(1-\theta)H}2
 +\frac{E_n+\log S_n}{2\varphi(D)} .} \tag{1}
$$
For **each** $j$ the same bound holds with the last two terms doubled. In fact the portion of the positive valuation mass of $1-x_j$ outside $nQ$ at primes with exponent one is individually at most twice
$$
             (1-\theta)H+(E_n+\log S_n)/\varphi(D) .
$$

### Proof

Primes above $nQ$ cost at most $\log(n|Q|)$. Elsewhere $x_j$ is a unit. The positive valuation mass of $1-x_j$, weighted by $\log N\mathfrak p/[K:\mathbb Q]$, is at most $h(1-x_j)\le H+\log 2$. We can pay half that mass toward the radical, leaving only half the contribution of primes of exponent one.

Write
$$
 \mathcal I=\{d\mid n:d/(d,t)=D\}.
$$
Comparing roots gives
$$
 \prod_{(j,D)=1}(\gamma^t-\zeta_D^j)
     =\prod_{d\in\mathcal I}\Phi_d(\gamma),
 \qquad n\in\mathcal I,\qquad \sum_{d\in\mathcal I}\varphi(d)=t\varphi(D).
$$
At any fixed prime outside $nQ$ the nonunit factor, if present, is unique on each side. The roots of unity remain distinct, and $X^n-1$ is separable in the residue field. The index on the right is the reduced order of $\gamma$. If it is $n$, the underlying rational prime is outside the discriminant, since repeated nonzero roots would give reduced order one. Its first rank is $n$ by the root formula. If its exponent on the left is one, then the exponent in $U_n$ is one too, since
$\Phi_n(\gamma)=\Phi_n(\alpha,\beta)/\beta^{\varphi(n)}$, $\beta$ is a unit there and all other factors of $U_n$ are units. These identities can be read after passing to a field containing the individual roots, accounting for ramification indices. Equivalently in $K$ itself use $U_n=\beta^{n-1}(\gamma^n-1)/(\gamma-1)$ with $\beta=P/(1+\gamma)$. Summed over $j$, the normalized cost for this order is at most $\log S_n$.

For all smaller orders together the normalized mass, even with full multiplicities, is at most
$$
 \sum_{d\in\mathcal I,\ d<n} h(\Phi_d(\gamma))
 \le (t\varphi(D)-\varphi(n))h+E_n.
$$
Indeed the nonarchimedean bound is immediate from integrality and the archimedean bound follows by reciprocity from $\log \sup_{|z|\le1}|\Phi_d(z)|\le 2\cdot 2^{\omega(d)}\log(2d)$ as in the rational budget, with $d=1$ direct. Sum over divisors using $\sum_{d\mid n}2^{\omega(d)}=\tau(n^2)$. Division by $\varphi(D)$ proves (1). Finally the Galois group over $\mathbb Q(\gamma)$ has at most two orbits on primitive roots, each of size at least $\varphi(D)/2$ since $[\mathbb Q(\gamma):\mathbb Q]\le2$. The nonnegative exponent-one cost is constant on each orbit. This gives the individual bound.

## A choice of conductor for every index

As $n\to\infty$ take
$$
 y=\frac{\log n}{(\log\log n)^2},\qquad
 D=\prod_{p\mid n,\ p\le y} p .
$$
In particular $D=n^{o(1)}$ since $\log D\le y\log y$. Only **one** copy of each small prime goes into $D$, however high its exponent. Then
$$
 \theta=\prod_{p\mid n,\ p>y}(1-1/p)=1-o(1).
$$
Indeed the primes from $y$ to $\log n$ cost $o(1)$ in reciprocal sum by Mertens, and there are at most $\log n/\log\log n$ larger prime factors. Thus $H=n^{1-o(1)}h$ and $[K:\mathbb Q]\le 2D=n^{o(1)}$. At any unbounded family of failures, even with varying coefficients,
$$
               R_K(x_j)\le (1/2+o(1))H
                 \qquad\text{for every primitive }j .
$$
Here $\log |Q|\le 2h$ and $E_n=n^{o(1)}$. This argument does not assert that the earlier factors $U_{n/p}$ are themselves powerful. It isolates the order $n$ contribution instead.

**Example.** For $n=2^4\cdot3^2\cdot5\cdot101$ take $D=30$ and $t=24\cdot101$ for illustration. The only orders left are $720$ and $72720$. The target fraction rises from $\varphi(n)/n=80/303$ to $100/101$. Each of the eight twists uses a primitive thirtieth root of unity.

## A weak but degree-dependent abc input that would suffice

Fix the sequence. Suppose, only on these twists, that some $1\le C<2$, $A>0$ satisfy
$$
             h(x_j)\le C R_K(x_j)+O_{\gamma}((2D)^A)
$$
for all $D,t$ above (the average over $j$ suffices). This is an extra conjectural input. The constant in the power error may depend arbitrarily on the fixed sequence. Then **every sufficiently large index** has
$$
        \log S_n \ge (2/C-1-o(1))\varphi(n)h
$$
by (1) and $D=n^{o(1)}$. Thus the conditional conclusion gives primes of exponent one. If the estimate is available for every $C>1$ arbitrarily close to one, this gives the expected full asymptotic, since $S_n$ divides $|\Phi_n(\alpha,\beta)|$.

A tradeoff allows still larger errors. Choose $0<c<1$ and $y=(\log n)^c$. Mertens gives $\theta\ge c-o(1)$ and $\log D\le y\log y$. The same argument gives a positive proportion of the target mass for $C<2/(2-c)$, allowing error $O_\gamma(\exp((\log(2D))^B))$ for any fixed $B<1/c$. Indeed the fraction retained is at least $1-(2-2/C)/c-o(1)$. This changes the required rate and field simultaneously. The original rational abc conjecture has no stated uniformity in growing cyclotomic fields, and no unconditional all-index theorem follows.

