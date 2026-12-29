# A height bound for square values of a polynomial

**Proof draft for review.** The [one-sided Padé argument](square-index.md) needs one sign to carry more than three quarters of the weight. A different argument can work with **any fixed share greater than half** if the input has enough height compared with the degree. The following estimate is uniform in the number field. All logarithms here are to base two.

Let $F\in\mathbb Z[X]$ be squarefree of degree $d\ge1$, with $F(0)=1$ and all roots of modulus one. Let $z\ne0$ belong to a number field $K$. Write $H=h_2(z)>0$ for the absolute logarithmic Weil height in bits. For every place $v$ with $|z|_v<1$, assign the weight
$$
 w_v=-\frac{\log_2 |z|_v}{[K:\mathbb Q]}.
$$
Use ordinary real absolute values, squared complex absolute values and $(N\mathfrak p)^{-v_{\mathfrak p}}$ at finite places. By the product formula these weights sum to $H$. Let
$$
 \eta=\min_S\left|\frac{\sum_{v\in S}w_v}{H}-\frac12\right|,
$$
where $S$ ranges over subsets of those places. The field matters here, since extending it can split a weight.

**Proposed bound.** If $F(z)$ is a square in $K$, then
$$
 \boxed{H\eta^2\le 200 d.} \tag{1}
$$
The constant is convenient, with no optimality claim. No smallness assumption at every individual place is needed.

![The closer the sign weights can come to balancing, the greater the height needed.](height-gap.svg)

## 1. An integer approximation of controlled size

Assume $\eta>0$ and put
$$
 r=\lceil4d/\eta\rceil,\qquad s=\lfloor(2-\eta)r\rfloor,\quad f(X)=\sqrt{F(X)},\quad f(0)=1.
$$
We have $r\ge8$. Write $f_j$ for the series coefficients. On $|X|=1/2$ one has $|f|\le2^{d/2}$ by factoring $F$ with constant term one. Thus $|f_j|\le2^{j+d/2}$. Also $4^j f_j$ is integral by the binomial expansion, using $4^i\binom{1/2}{i}\in\mathbb Z$.

There are integer polynomials $A,B$, not both zero, of degrees at most $r$ with coefficients bounded by $M=2^{\lceil18r/\eta\rceil}$, satisfying $A-Bf=O(X^s)$ formally. To see this, impose the first $s$ coefficient conditions and multiply row $j$ by $4^j$, starting with $j=0$. Each entry has absolute value at most $2^{7r}$. With $2r+2$ inputs from $0$ through $M$, each row takes at most $2^{8r}M$ values since $2(2r+2)+1\le2^r$. The number of input vectors exceeds the output bound since
$$
 (2r+2-s)\log_2 M\ge18r^2>8rs .
$$
Subtract inputs giving the same outputs.

## 2. An exact equality at high height

Suppose $F(z)=y^2$, $y\in K$. At a small finite place use the series when $|z|_v<|4|_v$. At a small infinite place use it when the ordinary modulus is at most $1/4$. In these ranges it converges to one of $\pm y$. At the remaining small places assign signs arbitrarily. There is a choice $\sigma$ matching the assigned sign at places of total weight at least $(1/2+\eta)H$.

For $Z=A(z)-\sigma yB(z)$, we claim that if $Z\ne0$ the product formula gives
$$
 0\le (r+d/2)H-s(1/2+\eta)H+28r/\eta. \tag{2}
$$

* At finite places outside the small set the bound is $\max(1,|z|_v)^{r+d/2}$ by integrality and $y^2=F(z)$. At small ones use one, improved to $|z|_v^s |4|_v^{-s}$ at matching places. This follows by bounding the tail with the ultrametric inequality. When the series test was skipped this last bound is at least one, so the arbitrary assignment causes no problem. The total normalized cost of $|4|_v^{-s}$ over finite places is at most $2s$ bits.
* In ordinary modulus at each infinite embedding, use $2^{25r/\eta}\max(1,|z|)^{r+d/2}$, with a factor $|z|^s$ gained at matching small places. For the trivial bound use $|y|\le2^{d/2}\max(1,|z|)^{d/2}$ and at most $r+1$ terms in either polynomial. If $1/4<|z|<1$, allowing the factor $|z|^s$ costs at most $2s$ bits. At $|z|\le1/4$ the matching tail is at most $2(r+1)M2^{s+d/2}|z|^s$ by the coefficient estimate. All three bounds fit since $\log_2 M\le19r/\eta$. Squaring at complex places and dividing by the field degree costs at most $25r/\eta$ bits in total.

Adding proves (2), since $2s\le4r$ and $\eta\le1/2$. But
$$
 s(1/2+\eta)-r-d/2\ge \eta r-1-d/2\ge\eta r/2.
$$
Thus $H\eta^2>56$ forces $Z=0$.

## 3. The root of an integer polynomial

In the latter case $z$ is a root of $P=A^2-FB^2$, a nonzero integer polynomial since $F$ has a simple root. With $\|\cdot\|_1$ denoting the sum of absolute coefficient values,
$$
 \log_2\|P\|_1\le\log_2\big((1+2^d)(r+1)^2 M^2\big)
 \le 40r/\eta\le 180d/\eta^2 .
$$
Here $r\le(9/2)d/\eta$. To see directly that $H\le\log_2\|P\|_1$, take the leading coefficient $c$. At a finite place with $|z|_v>1$, the equation gives $|z|_v\le|c|_v^{-1}$. At an infinite embedding it gives $|z|\le\|P\|_1/|c|$ when $|z|>1$. The leading coefficient cancels on summing by the product formula. This proves (1).

## 4. Prime squares

Take integer characteristic roots $a,b$ with $|a|>|b|>0$, coprime. Use $K=\mathbb Q$, $F(X)=1+\cdots+X^{p-1}$ and $z=\pm(b/a)^p$ for odd prime $p$. The two signs concern $p^2$ and $2p^2$ respectively. Write $W=\log_2 |a|$. The height is $pW$ and the relative gap $\eta$ is the distance from $1/2$ to the nearest $\log_2 u/W$ for a unitary divisor $u$ of $|b|$. This follows by taking whole prime powers and possibly the remaining real weight. Reversing $a,b$ gives the same height and uses the unitary divisors of $|a|$ instead.

Thus if **either orientation** gives $W\eta^2>200$, the two cyclotomic factors are nonsquares for every odd prime $p$, since the normalization is by a square. For all sufficiently large $p$ they give witnesses by [the order argument](square-index.md). Small primes may divide the discriminant or the first coefficient.

For instance take $a=2^{12001}3^{3000}$ and $b=5^{4500}$. Both orientations allow a split between one quarter and three quarters. In the reversed orientation $W=12001+3000\log_2 3$ and $W\eta^2=(12001-W/2)^2/W>700$. This last inequality follows already from $\log_2 3<8/5$. Hence (1) covers this example. The size of these roots illustrates the limitation of the numerical constant.

The same height bound applies in [the twisted prime proof](twisted-prime.md) once $F(z)$ has been shown to be a square. There $H=tW$ in bits, since multiplying by a root of unity does not change a local weight. It also applies to arbitrary squarefree cyclotomic polynomials in [the real](balanced-pade.md) and [complex](complex-pade.md) arguments. It cannot treat an extra nonsquare factor such as a returning prime without further input.

Ian Doxsee used Astra 6.3 extensively. This is a paper argument pending independent review.

[Exact arithmetic checks](audit_height_gap.py) cover the constant estimates at 10,000 parameter pairs and bound the two weight splits in the example by rational inequalities. Run `python3 -B audit_height_gap.py`. The proof of (1) does not rely on this sample.
