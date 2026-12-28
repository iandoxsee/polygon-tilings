# How many different primes must a large exceptional index use?

**Proof draft for independent review.** The only deep inputs are Faltings's finiteness theorem and, separately, an explicit height bound of Bérczes, Evertse and Győry. Neither argument below has been formalized. No priority claim is intended.

Throughout, $P,Q$ are coprime nonzero integers, $U_0=0$, $U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$ and assume $\gamma=\alpha/\beta$ is not a root of unity. This excludes repeated roots. The discriminant $\Delta=P^2-4Q$ can have either sign. An **exception** at $n>1$ means no prime outside $\Delta$ makes its first appearance in $U_n$ to an odd exponent.

* **Uniform finiteness.** Fix any finite set of rational primes. Among indices $n$ using only those primes and satisfying $\varphi(n)\ge10$, only finitely many triples $(P,Q,n)$ are exceptions. In particular a single eventual threshold works for **all** these sequences, with no bound on the exponents, including that of 2. This proof gives no numerical threshold.
* **Effective result allowing new primes.** Fix the sequence instead. For every $0<\varepsilon<1/4$, all sufficiently large $n$ satisfying
  $$\operatorname{rad}(n)\le(\log n)^{1/4-\varepsilon}$$
  have the desired prime. Here $\operatorname{rad}(n)$ is the product of the distinct prime factors. Below we give an explicit necessary inequality for an exception. The bounds are large.

For example, both arguments apply to $2^a3^b5^c$, with any combination of growing exponents. The second one also allows $2^a p$ for primes $p$ growing as slowly as $a^{1/5}$. Neither addresses large prime indices. This is a sparse class of indices in [Granville's question, §7](https://arxiv.org/abs/1212.6306).

## 1. What a failure would force

Use the ordinary cyclotomic polynomial $\Phi_n$ and set
$$A_n=\beta^{\varphi(n)}\Phi_n(\gamma).$$
For $n>1$ it is a nonzero rational integer by symmetry and integrality, and $U_n=\prod_{d\mid n,\ d>1}A_d$. Suppose a rational prime $\ell$ divides $A_n$. It cannot divide $Q$, since then $U_n\equiv P^{n-1}\not\equiv0$ modulo $\ell$. At a place above $\ell$ both roots are units. The order of the reduced $\gamma$ is exactly $n/\ell^{v_\ell(n)}$. Indeed if $n=\ell^a r$ with $\ell\nmid r$, reduction of $\Phi_n$ is $\Phi_r$ to the power $\varphi(\ell^a)$, and $X^r-1$ is separable. This includes $a=0$.

If $\ell\nmid n$, the reduced roots are distinct, $\ell\nmid\Delta$, and the first index of $\ell$ is $n$. Its exponent in $U_n$ is exactly its exponent in $A_n$. Thus a failure implies
$$A_n=b z^2,\qquad z\in\mathbb Z,\quad b\ne0,\quad |b|\mid\operatorname{rad}(n). \tag{1}$$
Allow either sign. The argument needs no description of the valuations at primes dividing the index.

## 2. Reduce the exponents before bounding heights

Choose $k\mid n$ with exactly the same prime divisors and put $t=n/k$. Then
$$\Phi_n(X)=\Phi_k(X^t),\qquad A_n=(\beta^t)^{\varphi(k)}\Phi_k(\gamma^t). \tag{2}$$
Indeed the order of a root whose $t$-th power has order $k$ must be $kt$ since all primes dividing $t$ divide $k$. The roots are simple. The [exact sampling equivalence](../lean/FirstPrimes/Stride.lean) gives another interpretation of this reduction directly at the level of individual primes.

## 3. Uniformity in both coefficients

Let $\varphi(n)\ge10$. Choose $k$ minimal under divisibility as in Section 2 subject to $\varphi(k)\ge10$. Only finitely many $k$ occur for a fixed finite set of primes. Indeed either $k$ is squarefree or $p^2\mid k$ for some $p$ and $\varphi(k)=p\varphi(k/p)<10p$. Bounded totient gives finitely many possibilities, also clear by bounding each prime power.

For a fixed $k$ write $d=\varphi(k)/2$. Let $C_k$ be the monic polynomial with roots $\zeta+\zeta^{-1}$ for primitive $k$-th roots of unity up to inversion. The $d$ roots are distinct, none equals $-2$, and $C_k\in\mathbb Z[X]$ by Galois invariance. Put
$$x=\gamma^t+\gamma^{-t}=\frac{V_{2t}}{Q^t},\qquad V_j=\alpha^j+\beta^j.$$
By inverse pairing in (2),
$$A_n=Q^{td}C_k(x),\qquad x+2=\frac{V_t^2}{Q^t}.$$
Put $\delta=d\bmod 2$. From (1),
$$ (x+2)^\delta C_k(x)= b\left(\frac{z V_t^\delta}{Q^{t(d+\delta)/2}}\right)^2. \tag{3}$$
The extra factor when $d$ is odd removes the varying square class of $Q$. The polynomial is squarefree of degree $d+\delta\ge6$. For each of the finitely many $k,b$, the smooth projective model of $bY^2=(X+2)^\delta C_k(X)$ has genus $\lfloor(d+\delta-1)/2\rfloor\ge2$. By Faltings there are only finitely many rational points, hence finitely many possible $x$.

For completeness, recovering $t,P,Q$ from this conclusion needs a separate argument. In lowest terms the denominator of $x$ is exactly $|Q|^t$, since $V_{2t}\equiv P^{2t}$ modulo every prime dividing $Q$. If $|Q|\ge2$, both $t$ and $|Q|$ are bounded. For fixed $Q,t$, $V_{2t}$ is monic of degree $2t$ in $P$, so $P$ has only finitely many possibilities. For $|Q|=1$, the nondegenerate choices require $|P|\ge3$ when $Q=1$, and $|P|\ge1$ when $Q=-1$. In either case the roots are real and the larger absolute value is at least $(1+\sqrt5)/2$. Since $|x|=|\alpha|^{2t}+|\beta|^{2t}$, $t$ is bounded here too. This proves uniform finiteness.

## 4. An effective inequality for each fixed sequence

Fix $K=\mathbb Q(\alpha,\beta)$ of degree $D\le2$ and discriminant $D_K$. Take $S$ to consist of all archimedean places and the primes of $K$ over $Q$, put $s=|S|$ and write $Q_S$ for the product of the norms of the finite primes in $S$ (empty product 1). The two roots are $S$-units. For any $k$ as in Section 2 with $d=\varphi(k)\ge4$, equations (1) and (2) give
$$\Phi_k(\gamma^t)=b\left(z/\beta^{td/2}\right)^2.$$
Both arguments are $S$-integers. Primes dividing $b$ need not be added to $S$. The polynomial is separable and $b$ is a nonzero integer.

Let $h$ be absolute logarithmic Weil height, and $H=\log\max(1,\operatorname{rad}(n),\max_i|[X^i]\Phi_k|)$. The joint height in [Bérczes, Evertse and Győry, Theorem 2.2, equation (2.6)](https://arxiv.org/abs/1301.7168) is at most $H$ since the data are rational integers. Their bound yields the following necessary condition for a failure:
$$
\frac n k h(\gamma)\le
(4ds)^{212d^4s}|D_K|^{8d^3} Q_S^{20d^3}\exp(50d^4 D H). \tag{4}
$$
Here $h(\gamma)>0$ by nondegeneracy and $h(\gamma^t)=t h(\gamma)$. For bounded radicals use finitely many minimal $k$ as in Section 3, with 4 replacing 10. This already gives an effective result for fixed coefficients and any finite prime set.

For unbounded radicals put $R=\operatorname{rad}(n)$ and take $k=R$ once $\varphi(R)\ge4$. For every coefficient up to degree $d$, expansion of
$$\Phi_R(X)=\prod_{j\mid R}(1-X^j)^{\mu(R/j)}$$
bounds its absolute value by $(R+1)^{2^{\omega(R)}}$. Each factor contributes at most $R+1$ choices in the truncated series. Here $\omega$ counts distinct prime factors. Thus $H\le2^{\omega(R)}\log(R+1)=R^{o(1)}$, using $R\ge(\omega(R)+1)!$. Taking logarithms of (4) gives
$$\log n\le O_{P,Q}\big(R^4 2^{\omega(R)}\log(R+1)\big).$$
For any fixed $\varepsilon$ as in the claim, choose $\eta>0$ with $(4+\eta)(1/4-\varepsilon)<1$. The right side is $O_{P,Q,\eta}(R^{4+\eta})$ by the elementary factorial estimate. Substitution of the radical bound now gives a contradiction for large $n$. All bounds in this section are effective. The argument also works with $(\log n/\log\log n)^{1/4}$ times a sufficiently small constant depending on the sequence and a fixed bound for $\omega(n)$.

## References and checks

* A. Granville, [Primitive prime factors in second-order linear recurrence sequences](https://arxiv.org/abs/1212.6306), §7.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae 73 (1983), 349–366, [DOI](https://doi.org/10.1007/BF01388432), with erratum, Inventiones Mathematicae 75 (1984), 381.
* A. Bérczes, J.-H. Evertse and K. Győry, [Effective results for hyper- and superelliptic equations over number fields](https://arxiv.org/abs/1301.7168), Theorem 2.2.

[Exact checks](check_heights.py) test the polynomial identities, the reduced denominator and implication (1). They do not check either deep theorem or establish that the applications are new.
