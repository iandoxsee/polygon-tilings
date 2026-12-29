# A first correction to Frobenius rules out longer square relations

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with nontorsion root ratio. Let $\alpha,\beta$ be roots of $X^2-PX+Q$, $\Delta=P^2-4Q$, and $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$. A failure at $n$ means that no prime outside $\Delta$ first divides this sequence at positive index $n$ and occurs there to odd order.

Take $p$ the largest prime factor of $n$, $G=(\mathbb Z/n)^\times/\{\pm1\}$, $\zeta$ a primitive $n$th root of unity and $K=\mathbb Q(\zeta+\zeta^{-1})$. Put
$$
 B(X)=P^2-2Q-Q(X+X^{-1}),\qquad f(X)=B(X)R(X),
$$
where $R(X)$ can be any one of $1$, $\pm(2+X+X^{-1})$ and $-1\pm(X+X^{-1})$. The possible roots of $R$ are roots of unity of order dividing six.

**Short products.** Write $H=4(P^2+4|Q|)$. We propose that for sufficiently large $n$, any nonempty subset $I\subseteq G$ with
$$
 s=|I|\le\frac{\log p}{2000(\log\log n+\log H)}
$$
satisfies
$$
 \prod_{j\in I} f(\zeta^j)\quad\text{is not a square in }\mathbb Q(\zeta). \tag{1}
$$
All logarithms are natural. The constant is conservative. For (1) the threshold is absolute, so the coefficients may vary with $n$. Neither sign of $\Delta$ is excluded. The indices $j$ may have short additive relations, and even two of their reductions modulo $p$ may coincide.

Small conductors can give genuine square roots. At $P=2,Q=-1,n=7$, write $u=\zeta+\zeta^{-1}$. Then $u^3+u^2-2u-1=0$ yields $B(\zeta)=6+u=(3+u-u^2)^2$. Even $R=2+u$ is a square here, namely $(\zeta^4+\zeta^{-4})^2$. The range in (1) permits no positive $s$ in this example.

**Consequence for Lucas sequences.** For fixed coefficients at any sufficiently large failure with $Q\not\equiv2\bmod4$, the class group of $K$ has 2-rank
$$
 \gg_{P,Q}\frac{\log n\,\log p}{\log\log n}. \tag{2}
$$
Use the ordinary class group for real roots and the narrow class group for complex roots. In particular for $n=p^2$ or $n=pq$ with odd primes $p>q$, the lower bound is $\gg_{P,Q}(\log n)^2/\log\log n$. The [earlier argument](class-growth.md) gave $\gg_{P,Q}\log n\log\log n$ in general and additional bounds from the group action in particular families. There is no matching general upper bound here. This proof does not exclude every failure at prime squares or products of two primes.

![A sparse quotient forces separate divisibility in short intervals of a cyclic group.](frobenius-lift.svg)

## Why use a first correction?

A square root $y$ of the product in (1) can have exponentially many terms in $s$. Introducing one unknown exponent per term makes it expensive to lift a putative identity from roots of unity to formal variables.

Our replacement uses the congruence $y\,\sigma_\ell(y)\equiv y^{\ell+1}\bmod\ell$ for the Frobenius automorphism at an auxiliary prime $\ell$. Both sides are sparse. Their difference divided by $\ell$ has a denominator in just **one direction** after clearing the others. That denominator must divide short blocks of the numerator separately. Only the $s$ original directions enter the resulting linear system. The derivative of the correction then contradicts divisibility at a single root.

## 1. An auxiliary prime distinguishing all relevant slopes

Write $n=Nm$ with $N=p^{v_p(n)}$. We may orient the representatives in $I$ and replace the primitive root by a conjugate so that $1\in I$. All indices are now understood after this rescaling. Put $L=\log n$. The allowed range with $s\ge1$ implies $p\ge L^{2000}$ and $\log H\le L$.

For each $j\in I$ other than 1, there is at most one reduced rational $a/b$ with
$$
 1\le |a|\le p^{1/3},\qquad 1\le b\le p^{1/3},\qquad a\equiv b j\bmod N.
$$
Indeed a nonzero cross difference is smaller than $N$ in absolute value. Form an integer $D$ by multiplying $6n$ by all the nonzero factors $a,b,a-b,a+b$ from these ratios. Thus $\log|D|\ll(s+1)L$.

Put $Y=L^{128}$. We will find a prime $Y/2<\ell\le Y$ avoiding $2nPQ\Delta$ such that the reduction $\lambda$ of $\alpha/\beta$ satisfies $\lambda^D\ne1$. We allow the roots to be in the quadratic extension of the prime field. The order of $\lambda$ divides $\ell-1$ or $\ell+1$, since Frobenius fixes or interchanges the roots.

First, apart from $O(L)$ primes dividing $2nPQ\Delta$ and $O(Y^{4/5} L)$ further primes, this order exceeds $Y^{2/5}$. Indeed an order at most this large forces $\ell\mid U_i$ for some $1\le i\le Y^{2/5}$, and the combined logarithm of the absolute values of those nonzero terms is $O(Y^{4/5}\log H)$ by the recurrence. The prime number theorem thus supplies $(1+o(1))Y/(2\log Y)$ remaining primes. If every one had $\lambda^D=1$, we would have
$$
 \sum_{Y/2<\ell\le Y,\ \ell\ {\rm prime}}\sum_{\pm}
 \log\gcd(D,\ell\pm1)\ \ge\ (1/5+o(1))Y.
$$

Here is an upper bound for the same sum. Expand by prime powers $q^a\mid D$, with weight $\log q$ for each. For $q^a>Y^{1/4}$ count integers in the two progressions. The cost is at most $2(Y^{3/4}+1)\log|D|=o(Y)$ since $\log|D|\ll L^2$. For $q^a\le Y^{1/4}$ apply the Brun–Titchmarsh inequality up to $Y$ in each progression $\pm1\bmod q^a$. This costs at most
$$
 \frac{16Y}{3\log Y}
 \sum_{q^a\mid D}\frac{\log q}{\varphi(q^a)}
 \ \le\ \frac{16Y}{3\log Y}(2\log L+O(1)).
$$
Indeed terms with $a\ge2$ have bounded sum by geometric series. For $a=1$ sum up to $L^2$ by Mertens' estimate $\sum_{q\le x}(\log q)/(q-1)=\log x+O(1)$, and use $O(\log|D|/L^2)$ above that cutoff. The resulting upper bound $(1/12+o(1))Y$ gives the required contradiction.

Over $\overline{\mathbb F}_\ell$ the roots $\lambda,\lambda^{-1}$ of $B$ are distinct and simple, and neither is a root of $R$. Write
$$
 E(X)=\frac{f(X^\ell)-f(X)^\ell}{\ell}\in\mathbb Z[X,X^{-1}],\qquad
 d=(\ell-1)/2.
$$
The derivative satisfies
$$
 E'(\lambda)=\lambda^{\ell-1} f'(\lambda^\ell)\ne0\quad\bmod\ell ,
$$
by differentiation before reduction, since $\lambda^\ell$ is either $\lambda$ or $\lambda^{-1}$. Consequently $E$ has order at most one at $\lambda$, including order zero if its value is nonzero. But $f^d$ has order $d\ge2$ there.

## 2. Keeping only the largest prime power as a variable

Write $\zeta=\rho\omega$ where $\rho$ has order $m$ and $\omega$ has order $N$. Put $\mathcal A=\mathbb Z[\rho]$. We use two elementary features of $\mathcal A[\omega]=\mathbb Z[\zeta]$.

* The only relations between the $N$ powers of $\omega$ over $\mathcal A$ are generated by the $N/p$ shifts of $\Phi_N=1+X^{N/p}+\cdots+X^{(p-1)N/p}$. This follows by division by that monic polynomial, since the field degree is $\varphi(N)$ by coprimality. The same description holds after reduction modulo $\ell$ by the free power basis. In particular a polynomial supported on fewer than $p$ residues which vanishes at $\omega$ must vanish coefficient by coefficient, even modulo $\ell$.
* For $x\in\mathbb Z[\zeta]$, let $M(x)$ be the mean of squared absolute values over the embeddings. There is an expansion $x=\sum_{i=0}^{N-1}x_i\omega^i$ with $x_i\in\mathcal A$ and at most $2M(x)$ nonzero terms. Indeed group an arbitrary integral expansion into blocks $i=b+tN/p$ for $0\le b<N/p$, $0\le t<p$. Averaging over units modulo $N$, cross terms between blocks vanish, while the mean multiplier for distinct positions in one block is $-1/(p-1)$. With $\bar x_b$ the mean within a block this gives
$$
 M(x)=\frac p{p-1}\sum_b\sum_{i\text{ in block }b}M(x_i-\bar x_b).
$$
Subtract one common entry in each block from that block, preserving $x$. The mean cost of a uniformly chosen entry in the sum of squared lengths equals twice the sum around the mean. Thus some choices give total at most $2M(x)$. Every nonzero integral coefficient has mean squared length at least one by the norm.

Suppose $y^2=F=\prod_{j\in I} f_j$ with $f_j=f(\zeta^j)$. Then $y$ is integral, and $M(y)\le H^s$ by the triangle inequality. The previous expansion has at most $2H^s$ terms. Let $\sigma_\ell$ send $\zeta$ to $\zeta^\ell$ and put
$$
 W=\frac{y\sigma_\ell(y)-F^{d+1}}{\ell}.
$$
This is integral since $\sigma_\ell(y)\equiv y^\ell\bmod\ell$. The numerator has an expansion of length at most $4H^{2s}+(4d+5)^s$ since $f$ has exponents in $[-2,2]$. This is less than $p$, so every coefficient in that expansion after collecting powers modulo $N$ is divisible by $\ell$ in $\mathcal A$. Thus $W$ has the same support bound.

Square the defining identity for $W$, divide the difference by $\ell$, and reduce modulo $\ell$. Writing $E_j=E(\zeta^j)$ gives
$$
 2F^{d+1}W=F\sum_{j\in I} E_j\prod_{h\ne j} f_h^\ell
 \pmod\ell .
$$
We can cancel $F$. Indeed the reduction of $\zeta^j$ at every prime above $\ell$ has order $n$ since $\ell\nmid n$. It cannot be any root of $f$, since $\lambda^D\ne1$ with $n\mid D$ and the remaining roots outside $B$ have order at most six. We obtain
$$
 f_1^d T=E_1\prod_{j\ne 1} f_j^\ell,\qquad
 T=2W\prod_{j\ne1} f_j^d
 - f_1^{\ell-d}\sum_{j\ne1}E_j\prod_{h\ne1,j}f_h^\ell
 \pmod\ell . \tag{3}
$$
All differences of polynomials in (3), with $\omega$ viewed as the variable, have support at most
$$
 M_0=(1000H^2\ell^3)^s
$$
after collecting modulo $N$. Indeed each $f_j^k$ for $k\le\ell$ and each $E_j$ costs at most $4\ell+1$ terms. Multiply the bound for $W$ by $(4\ell+1)^s$ and add $s(4\ell+1)^s$. The same bound holds for $T$.

Since $M_0<p$ for large $n$, the first feature above promotes (3) to a coefficient identity in the cyclic ring. Reduce the coefficients in $\mathcal A$ at any prime over $\ell$ and still denote the image of $\rho$ by $\rho$. We have obtained
$$
 f(\rho X)^d T(X)=
 E(\rho X)\prod_{j\ne1}f(\rho^j X^j)^\ell
 \quad\text{in }\overline{\mathbb F}_\ell[X,X^{-1}]/(X^N-1).
 \tag{4}
$$
This step uses all the coefficients of the cyclotomic relation before choosing a residue field. Vanishing at just one primitive root in characteristic $\ell$ would not suffice.


## 3. Divisibility in short blocks

The left side of (4) occupies a union of at most $M_0$ intervals of consecutive residues of length $4d+1$, one centered at each exponent of $T$. Their total length is less than $N$. Merge touching or overlapping intervals into connected blocks, cutting the circle in a gap. On each block the identity lifts to ordinary Laurent polynomials after choosing consecutive integer representatives. Indeed each translate of $f(\rho X)^d$ lies entirely within one block. Consequently the sum of the right-hand terms there is divisible by $f(\rho X)^d$. At each residue outside the blocks put all terms at that residue into a singleton block. Their coefficient sum is zero, so divisibility holds there too.

Keep each right-hand monomial separately, writing its exponent as $b\cdot\mathbf j$ for a vector $b$ of integers in $[-2\ell,2\ell]^s$ and the vector $\mathbf j$ of our chosen representatives starting at 1. Label coordinates by the representatives themselves. In each nonempty block choose a base term $b_0$. Write $k_b$ for the difference from its position to that of $b$, in the consecutive representatives. Then
$$
 |k_b|\le(4d+1)M_0,\qquad
 (b-b_0-k_b e_1)\cdot\mathbf j=0\bmod N,
$$
where $e_1$ is the first standard basis vector. Let $V$ be the rational nullspace of all these rows. Every square minor has absolute value at most
$$
 M_1=(10s\ell)^s M_0<p^{1/3}.
$$
Indeed only the first column has entries above $4\ell$ in absolute value. Bound that column by $10\ell M_0$ and expand by permutations. For the asymptotic inequalities, $\ell\le L^{128}$, $s\le L$, and for large $n$ we have $(10s\ell)(1000H^2\ell^3)\le L^{520}H^2$. Thus $M_1\le p^{520/2000}$. This also justifies the earlier support and interval length bounds.

The coordinate function $v\mapsto v_1$ on $V$ is nonzero. Otherwise $e_1$ belongs to the row space, so multiplying by a nonzero minor of absolute value at most $M_1$ puts it in the integer row span, impossible by evaluation at $\mathbf j$ modulo $N$. Consider any other coordinate proportional to the first on $V$. Its proportionality factor is precisely one of the short ratios $a/b$ of §1. To see this, append $e_1$ to a basis of independent rows. The coordinate row lies in the enlarged span. Cramer's rule, using a nonsingular column minor of this basis, gives an integer relation $b e_j-a e_1$ in the original integer row span for $|a|,|b|\le M_1$, $b\ne0$. The appended coordinate rows cost no extra factor in either determinant, by expansion there. Evaluation modulo $N$ gives $bj\equiv a$, so $a\ne0$ since $j$ is a unit. Reduction of the fraction preserves the congruence because $|b|<p$.

Choose integral vectors $u,v$ in $V$ with $u_1\ne0$, $v_1=0$ and $v_j\ne0$ at every coordinate not proportional to the first. For $v$ this just avoids finitely many proper hyperplanes of $V\cap\{v_1=0\}$ over the rationals, then clears denominators. If no such coordinates exist take $v=0$.

## 4. The contradiction

Replace $X^j$ by $X^{u_j}Y^{v_j}$ in each right-hand factor of (4), retaining the constants $\rho^j$. In each block the monomials now differ from its base monomial by $X^{k_b u_1}$, since both vectors satisfy all the rows. The lifted block divisibility therefore gives
$$
 f(\rho X^{u_1})^d\ \bigm|
 E(\rho X^{u_1})\prod_{j\ne1}
 f(\rho^j X^{u_j}Y^{v_j})^\ell
$$
as ordinary Laurent polynomials over $\overline{\mathbb F}_\ell$.

Take any nonzero $x$ with $\rho x^{u_1}=\lambda$. No factor in the product vanishes identically at $X=x$ as a function of $Y$. This is immediate if $v_j\ne0$. Otherwise $u_j/u_1=a/b$ is a recorded slope. Put $z=\rho^j x^{u_j}$. Then
$$
 z^b=\rho^{jb-a}\lambda^a.
$$
If $z^6=1$, raising to $6m$ implies $\lambda^{6ma}=1$, impossible since $6ma\mid D$. If $z=\lambda^{\pm1}$, raising to $m$ gives $\lambda^{m(a\mp b)}=1$. As $m(a\mp b)\mid D$ whenever $a\mp b\ne0$, this forces $a=\pm b$ with that same sign. Thus $b=1$ and $j\equiv\pm1\bmod N$. We now have $\rho^{j\mp1}=1$, so $j\equiv\pm1\bmod m$ with the same sign, contradicting distinctness in $G$.

Let $e$ be the order of the zero of $\rho X^{u_1}-\lambda$ at $x$. This allows $e>1$ in positive characteristic. The left side has order $de$ and the right side has order at most $e$ over $\overline{\mathbb F}_\ell(Y)$ by the derivative computation in §1. This proves (1).

## 5. The rank bound

Use [the unramified classes from §1 of the class-group argument](class-growth.md#1-from-failure-to-unramified-classes). With its choice of $R$, a failure supplies $J\subseteq G$ of size at least $\sqrt n/5$. In the square-class group of $K$ the ratios $f(\zeta^j)/f(\zeta)$ for $j\in J$ span a space whose dimension is at most the stated 2-rank. This uses the ordinary class group for the even-$PQ$ real case. For real roots and odd $P,Q$ use [the Lean theorem](../../lean/proof.md) directly, since there are no failures for $n\ge13$.

Take $t=\lfloor(\log p)/(4000(\log\log n+\log H))\rfloor$. If $t\ge1$, the products of these classes on all $t$-element subsets are distinct. A collision would yield (1) with a square on the nonempty symmetric difference. Hence the dimension is at least
$$
 \log_2\binom{|J|}{t}\ge t\log_2(|J|/t)
 \gg \frac{\log n\log p}{\log\log n}.
$$
For $t=0$ and fixed $P,Q$ the [previous rank bound](class-growth.md#4-counting-many-square-classes) is stronger, which completes (2).

**Variable parameters.** The counting argument for $t\ge1$ is uniform, giving an absolute lower bound $\gg (\log n)\log p/(\log\log n+\log H)$ for the rank in that range, subject to the same parity and root conventions. If a complex-root sequence with $Q\equiv2\bmod4$ fails at $n$ and $a^2\mid n$ for a prime $a$, [sample at stride $a$](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). The sampled coefficients are $P'=\alpha^a+\beta^a$, $Q'=Q^a$, with $4\mid Q'$ and $H'\le H^{2a}$, and the largest prime of $n/a$ is still $p$. Thus at $K_{n/a}=\mathbb Q(\zeta_{n/a}+\zeta_{n/a}^{-1})$ the narrow rank is
$$
 \gg\frac{(\log n)\log p}{\log\log n+2a\log H}
 \qquad\text{if}\qquad 4000(\log\log n+2a\log H)\le\log p.
$$
Here $n/a\ge\sqrt n$ ensures uniformity in $a$.

The same proof of (1) also permits growing weights in the [signature criterion](moving.md). Whenever the reduction there forces a square product of at most $2w$ distinct factors, it suffices to have $2w\le(\log p)/(2000(\log\log n+\log H))$ for the actual conductor of that relation. No assumption about the distribution of successful signature tests is made.

## Scope and checks

Run the [algebra audit](audit_frobenius_lift.py) with Python 3 and assertions enabled. The audit checked 210 split and 54 nonsplit derivative examples for real and complex parameters, 126 cyclic coefficient identities under deliberately constructed squares and 820 separate block divisions. It does not verify the analytic estimates for the auxiliary prime or the class field theory input.

This draft relies on the cited arguments, has not been formalized in Lean and makes no claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, checks and exposition.
