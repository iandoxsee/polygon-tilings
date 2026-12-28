# Primitive prime multiplicities in Lucas and Lehmer sequences

**Research draft for independent review.** For almost all indices, a nondegenerate Lucas sequence has a new prime occurring an odd number of times. We propose a stronger statement that also treats higher powers, varying sequences and large divisors of a random integer. It uses the [Pell counting argument](pell-box.md) and the [gap between prime factors](pell-tail.md). Ian Doxsee used Astra extensively to develop, test and write these arguments. We make no priority claim.

~~~text
Sequence       Index      Term      Prime not seen earlier      Multiplicity
Fibonacci        12        144      none                         —
Fibonacci        13        233      233                          1
Pell              7        169      13                           2
Pell             13      33461      33461                        1
~~~

At Pell index 7 there is a new prime, but its multiplicity makes the whole term a square. The theorem concerns how often this extra complication can occur.

**Follow-ups.** The [internal audit](lucas-audit.md#4-a-sharper-tail-estimate-suggested-by-the-audit) gives a proposed improvement to $\delta=1/1000$ in the statement below. For samples built from distinct primes with arbitrary repetitions, see [the repeated-prime argument](lucas-corners.md).

## 1. Statement

Take integers $A,Q$ with $D=A-4Q$ and $AQD\ne0$. Put

$$
\alpha=(\sqrt A+\sqrt D)/2,\quad \beta=(\sqrt A-\sqrt D)/2,\quad
g=\alpha/\beta .
$$

Require that $g$ is not a root of unity. We use the integer sequence

$$
U_j^*=\begin{cases}
(\alpha^j-\beta^j)/(\alpha-\beta)&j\text{ odd},\\
(\alpha^j-\beta^j)/(\alpha^2-\beta^2)&j\text{ even}.
\end{cases}
$$

These are Lehmer numbers with the indicated normalization. We allow noncoprime parameters. They start at 0, 1 and satisfy $U_j^*=c_j U_{j-1}^*-Q U_{j-2}^*$ with $c_j=A$ for odd $j$ and 1 for even $j$. Taking $A=P^2$ gives the ordinary Lucas sequence $U_0=0,U_1=1,U_j=P U_{j-1}-Q U_{j-2}$, with the factor $P$ restored at even indices using $\sqrt A=P$. The prime valuations in the statement are unchanged by this normalization.

For $m>2$ let $C_m=\Phi_m(\alpha,\beta)$ be the homogeneous cyclotomic factor. It is a nonzero integer by symmetry and even total degree. More explicitly,

$$
U_m^*=\prod_{\substack{j\mid m\\j>2}} C_j,\qquad
C_m=\prod_{j\mid m}(U_j^*)^{\mu(m/j)}
$$

where $\mu$ is the Möbius function. The denominators remove the first factor and, for even $m$, also the second.

**Proposed theorem.** Fix any real $K>0$. Say $m$ fails if, for some admissible pair and integer $k$ in the ranges

$$
1\le |A|,|Q|\le(\log m)^K,\qquad 2\le k\le(\log m)^K,
$$

there is no prime $\lambda\nmid 2AQDm$ such that $k\nmid v_\lambda(C_m)$. With $\delta=1/2000000$, uniformly in $N$ and for sufficiently large $B$,

$$
\frac1N\#\{n\le N:\exists\,m\mid n,\ m>B,\ m\text{ fails}\}
\ll_K (\log B)^{-\delta}.
$$

In particular only $O_K(N/(\log N)^\delta)$ indices up to $N$ fail, by taking $B=\sqrt N$. The same density-one set of successful indices works for **all** the parameters and exponents in these ranges at once. The prime may depend on all three. For ordinary Lucas parameters with $|P|,|Q|\le(\log m)^K$, apply the assertion with $2K$.

Why is the prime new? Both roots are units modulo every prime over $\lambda$. Since $\lambda\nmid m$, reduction of $\Phi_m$ has precisely the primitive $m$th roots for its zeros, by separability of $X^m-1$. The ratio $g$ therefore has order $m$. Thus $\lambda$ divides no earlier positive term, and $v_\lambda(U_m^*)=v_\lambda(C_m)$. The same holds for ordinary Lucas terms. Neither the term nor its primitive factor can then be a $k$th power, even in absolute value.

For comparison, Bilu, Hanrot and Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. Reine Angew. Math. 539 (2001), 75–122, prove existence of a primitive divisor beyond index 30 under their hypotheses. Here we study its multiplicity on a density-one set. This draft does not guarantee valuation one, a single prime working for all $k$, or an exclusion for arbitrary exponents beyond the stated range.

## 2. Uniform supply of auxiliary primes

We give the details because a fixed-modulus argument alone does not justify the simultaneous assertion. Fix $C>0$, let $Y$ grow and suppose $|A|,|Q|,k\le(\log Y)^C$. Write $M=8|AD|k$. A positive constant times

$$
Y/(\varphi(M)\log Y)
$$

primes $\ell\in(Y/2,Y]$ satisfy
$\ell\equiv1\bmod M$, $\ell-1=sR$ with $R>Y^{3/5}$ prime, and $g^s\ne1$ modulo $\ell$. The last condition is understood in the prime field. Quadratic reciprocity gives both square roots there, the two roots are units, and the choices can only invert $g$. In particular $M\mid s$ for large $Y$ and $2k\mid s$.

To prove this, sum $\log(\ell-1)$ in the progression on the dyadic interval. The sum is $(1+o(1))Y/(2\varphi(M))$ by the prime number theorem in progressions for polylogarithmic moduli, also a consequence of Bombieri–Vinogradov. Expand by prime powers $q^j\mid\ell-1$.

* The contributions for $q\mid M$ and $j\le v_q(M)$ total at most $\log M$ per prime $\ell$. For $j>v_q(M)$ with $q^j\le Y^{0.1}$ use Brun–Titchmarsh at modulus $M q^{j-v_q(M)}$. Summing the extra geometric factors costs $O(Y\log(2M)/(\varphi(M)\log Y))$.
* For $q\nmid M$, $j\ge2$ and $q^j\le Y^{0.1}$ use the same bound at modulus $M q^j$ and the convergence of $\sum_{q,j\ge2}(\log q)/\varphi(q^j)$, where the sum runs over primes $q$ and powers $j\ge2$. For all larger prime powers of exponent at least two, including those at primes in $M$, count integers to bound their contribution by $O(Y^{1-0.025})$, using $\sum_{q,j\ge2}(\log q)/q^{3j/4}<\infty$.
* For the first powers with $q\nmid M$, $q\le Y^{0.49}$, Bombieri–Vinogradov at $Y$ and $Y/2$ for moduli $Mq$ gives a contribution $(0.49+o(1))Y/(2\varphi(M))$. Indeed $M$ is polylogarithmic, the moduli are distinct for fixed $M$, and the theorem's logarithmic saving can absorb $\varphi(M)\log Y$. Use $\sum_{q\le x}(\log q)/(q-1)=\log x+O(1)$ and discard $q\mid M$ at cost $O(\log M)$ in this sum.
* For $Y^{0.49}<q\le Y^{0.60}$ apply Brun–Titchmarsh on the **interval of length $Y/2$** at modulus $Mq$. Partial summation gives an upper bound of $(2\log(0.51/0.40)+o(1))Y/(2\varphi(M))$. The integral here is $\int_{0.49}^{0.60}2\,dt/(1-t)$.

Since $0.49+2\log(0.51/0.40)<1$, a positive fraction of the original weight remains. If $g^s=1$ then $\ell\mid U_s^*$, and $s\le Y^{2/5}$. The product of the absolute values of these nonzero terms has logarithm $O_C(Y^{4/5}\log\log Y)$ by the recurrence. So we can discard all such primes. Each $R$ occurs at most $Y^{2/5}$ times. Retaining one prime per $R$ leaves

$$
J\gg_C Y^{3/5}/(\varphi(M)\log Y)
$$

tests. No selected $R$ is another selected $\ell$ since $R\le Y/8$. This also proves the same supply in a progression obtained by multiplying $M$ by another polylogarithmic integer, with that larger modulus in the estimate.

## 3. A higher-order character test

Count distinct primes $u_i>Y$ in $r\ge1$ intervals of integer lengths $H_i\ge Y^4$. Let $m=a\prod_i u_i$, and assume

$$
a(1+\log a)(20\log Y)^r\le Y^{0.09}.
$$

Let $b\ne0$ be an integer supported up to sign on primes dividing $2AQDa$, and $e_i\in\{0,\ldots,k-1\}$ fixed. We claim the number of tuples for which $b(\prod u_i^{e_i}) C_m$ is a $k$th power is

$$
\ll_C 16^r\varphi(M)(\log Y)Y^{-3/5}\prod_i H_i .
$$

The sign of $b$ is free to choose. None of the auxiliary primes divides it. At a selected $\ell$, take a complex multiplicative character $\chi$ of order $k$. Write $g=\gamma\zeta$, $\gamma^s=1$, $\zeta$ of order $R$. Hold fixed all $u_i\bmod s$ and $u_i\bmod\ell$, and vary $x_i=u_i\bmod R$ independently over $\mathbb F_R^\times$. The character test is that the following expression has character one:

$$
b\left(\prod u_i^{e_i}\right)\beta^{\varphi(a)\prod(u_i-1)}
\prod_{d\mid a}\ \prod_{S\subseteq\{1,\ldots,r\}}
\left(g^{d\prod_{i\in S}u_i}-1\right)^{\mu(a/d)(-1)^{r-|S|}} .
$$

This formula for $C_m$ follows by factoring $\beta^{\varphi(m)}$ from the homogeneous polynomial. For ambient integer tuples the expression itself defines the test by periodic extension. The character of the prefactor is fixed since $k\mid s$. The other terms are nonzero because their exponents are prime to $R$.

Choose an odd prime $T\le10\log Y$ not dividing $as$ by the prime number theorem. For each subset of the $r$ coordinates shift $x_i$ to $Tx_i$ on that subset only. Raise the character at this shifted tuple to $(-1)^{r-j}$ for a subset of size $j$, and multiply. A factor missing a coordinate cancels against its partner with that coordinate switched. Only the full subset in the test remains.

Put $z=\prod x_i$ and $G=\gamma^{\prod u_i}$. As $z$ runs uniformly over the nonzero residues, $\zeta^z$ runs over the nonidentity elements of the subgroup of order $R$. Include the identity at cost $O(1/R)$ in the mean, assigning zero to undefined values, then parametrize by $y^s$ for uniform $y\in\mathbb F_\ell^\times$. The product is the character of

$$
\prod_{j=0}^r\prod_{d\mid a}
\left((G y^{sT^j})^d-1\right)^{\mu(a/d)(-1)^{r-j}\binom rj}.
$$

Reduce exponents modulo $k$ to $0,\ldots,k-1$ to obtain a polynomial. This is legitimate away from zeros, which are possible on the sampled subgroup only at the added identity.

There is a simple root. Choose $w$ of exact order $a$ in the algebraic closure and solve $G y^{sT^r}=w$ with the $T$-part of the order of $y$ exactly $T^r$. Indeed $w/G$ has order prime to $T$. First take a root of order prime to $T$ and then multiply by a primitive $T^r$th root. At $j=r$ only $d=a$ vanishes, with exponent one and nonzero derivative. At $j<r$, the order of $G y^{sT^j}$ still contains $T$, so none of those factors vanishes.

The degree is at most $k s(1+T)^r a(1+\log a)$. The multiplicative character Weil bound gives an absolute mean $O(kY^{-0.01}+1/R)=o(1)$ since $s/\sqrt\ell<Y^{-0.1}$. The simple root excludes a $k$th power over the algebraic closure. Looking at the real part, the shifted product differs from 1 with probability at least $1/4$. Thus the original test fails with conditional probability at least $2^{-r-2}$ by a union bound. This argument does not assume equidistribution among the $k$ possible values.

Center the failure indicator over the $x_i$ for each fixed setting, setting the centered function to zero for zero $x_i$ or zero multiplier residues. Its period in each variable divides $\ell sR$. The [pairwise orthogonality and interval weights](pell-box.md#combining-periods-without-taking-their-full-product) apply verbatim since each $R$ is coprime to all other periods. The centered sum has second moment at most $J$, and absolute value at least $J2^{-r-2}$ on all passing prime tuples. Each tuple in the box has mass at least $4^{-r}/\prod H_i$. This proves the claim.

## 4. All indices, with parameters growing together

Use the [proof on a scale](pell-tail.md#1-work-on-one-scale) $X<m\le X^2$, $m\mid n\le N$, with $W=\log\log X$. Make one change to the starting point of its intervals of primes:

$$
t_0=(\log X)^{0.04},\qquad
t_j=t_0\,20000^j,\qquad 0\le j\le\lfloor W/20\rfloor.
$$

Indeed $0.04+(\log 20000)/20<0.55$, so the same Bonferroni comparison and empty-interval estimates hold. The repeated-prime exclusion above $\exp(W^4)$ still suffices. Except on a set of probability $O((\log X)^{-\delta})$ there is an index $j$ such that with $Y=\exp(4000t_j)$ **every** divisor in the scale has

$$
m=a\prod_{i=1}^r u_i,\qquad
a\le Y^{0.075},\quad u_i>Y^5\text{ distinct primes},\quad
1\le r\le5W,\quad \Omega(a)\le5W .
$$

Here $\Omega$ counts prime factors with multiplicity. Now $(\log m)^K\le(\log Y)^C$ for a constant $C$ depending only on $K$. The size condition in Section 3 follows since $r\log(20\log Y)=O(W^2)=o(\log Y)$.

If the assertion fails, every valuation of $C_m$ outside the primes of $2AQDm$ is divisible by $k$. Multiply by appropriate powers from 0 to $k-1$ of the primes inside this set and choose a sign to get a $k$th power. For each $a$ and fixed parameters there are at most $2k^{\omega(2AQDa)+r}=\exp(O_K(W^2))$ choices in Section 3, where $\omega$ counts distinct primes. This counts possible exponent patterns even if the numerical multipliers are enormous.

Use dyadic boxes for the large primes. Summing $1/m$ over the tuples in a box costs at most the count bound divided by $a\prod H_i$. Summing over $a$ introduces only $1+\log(Y^{0.075})$. The numbers of boxes, parameter choices, exponents, corrections and choices of $r$ together cost $\exp(O_K(W^2))$. The resulting sum for each $j$ is at most $Y^{-1/2}$ for large $X$. We can bound the probability of any such divisor by the reciprocal sum, without conditioning on the successful interval. Sum over $j$, add the discarded probability and then sum the scales $X=B,B^2,B^4,\ldots$ as in the [tail argument](pell-tail.md#4-consequences). This proves the proposed theorem.

For a fixed real Lucas sequence with $|Q|=1$, the [finiteness argument](lucas-units.md) treats indices built from a fixed prime set and one arbitrary additional prime. Its proof uses a separate logarithmic estimate.

For a different kind of estimate in the case of real roots with unit product in absolute value, see the [paired traces](pell-next.md#6-real-lehmer-ratios-with-unit-product). That argument excludes individual indices with sufficiently large repeated factors.

## 5. Reproduction and review

Run `python3 dominoes/lucas-check.py` with assertions enabled. The [checker](lucas-check.py) uses the integer recurrence for eight parameter choices including nonsquare $A$, negative $A$, complex roots and noncoprime parameters. It compares the alternating product with the isolated term on 24,000 tuples for $k=2,3,4,5,7$. It also checks 19,044 identities for the [fixed-gap argument](lucas-gaps.md). Small examples need only the local splitting and order conditions. These checks do not certify estimates for large $Y$.

The main points to audit are uniformity in the progression modulus, the simple root after reduction of exponents, and the order of the quantifiers in the union bound. The proof does not give a practical cutoff or classify the remaining exceptional indices.
