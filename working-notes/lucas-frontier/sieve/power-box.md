# A uniform exceptional count for arbitrary exponents

**Proposed theorem for independent review.** Fix a coprime nondegenerate Lucas or Lehmer sequence, an integer $k\ge2$ and a number $r\ge1$ of varying primes. For each $X$, fix an integer $1\le M\le X^{0.04}$ and **any** positive integers $a_1,\ldots,a_r$. For $r=1$ assume additionally that $v_2(M)\le B$ for a fixed $B$. For $r\ge2$ there is no such restriction. Put
$$
 n=M p_1^{a_1}\cdots p_r^{a_r}.
$$
Among ordered tuples of distinct primes $p_i\le X$, at most
$$
 O_{A,Q,k,r,B}\!\left(X^{r-3/10}\log X\right)
$$
lack a prime outside $2AQ(A-4Q)n$ which first divides the sequence at $n$ and whose valuation there is **not divisible by $k$**. For $k=2$ this is the odd-valuation question. The constant is uniform in $M$ and the exponents. The exceptional tuples may depend on these choices. For $r=1$ we may alternatively assume a bounded number of distinct prime divisors of $M$, with no restriction on multiplicities, by the variant in §2.

In particular at $p^2$ the count is $O(X^{7/10}\log X)$, allowing both signs of the discriminant. This permits infinitely many exceptional prime squares. For a simultaneous statement, fix $0<\varepsilon<3/10$. At most
$$
 O_{A,Q,k,r,B,\varepsilon}\!\left(X^{r-\varepsilon}(\log X)^r\right)
$$
tuples fail for **any** vector with $\prod_i a_i\le X^{3/10-\varepsilon}$, still for each $M$. Indeed there are $O_r(Z(1+\log Z)^{r-1})$ vectors of product at most $Z$, by successive harmonic summation.

For example, outside $O(X^{0.99}\log X)$ primes up to $X$, every exponent from 1 through $X^{0.29}$ works at $p^a$. The bound does not exclude an exceptional exponent depending on $p$ beyond this range. [Granville, §7](https://arxiv.org/abs/1212.6306) asks for all sufficiently large indices for each fixed sequence.

![The integer exponent of a dilation may be enormous, but the action modulo R can be prescribed by a small fraction.](power-box.svg)

**Idea.** In the [earlier argument](../../../dominoes/lucas-corners.md) each change of variables multiplies a surviving exponent by a power $T^D$. Large exponents make the degree in the character sum too large. We choose auxiliary primes so that the $D$th powers have small index. Two small primes $T,t$ in one coset then let us prescribe the multiplier $T/t$ itself. Clearing the denominator leaves a degree bound independent of the exponents. With a single varying prime we first reflect its residue to separate the two terms.

## 1. Reductions and notation

Use the [Lucas and Lehmer conventions](../../../dominoes/lucas-density.md#1-statement). Thus $A=(\alpha+\beta)^2$, $Q=\alpha\beta$ are coprime nonzero integers, $\Delta=A-4Q\ne0$, and $g=\alpha/\beta$ is nontorsion. For Lucas sequences $A=P^2$. Write
$$
 C_n=\beta^{\varphi(n)}\Phi_n(g)
$$
for the integer homogeneous cyclotomic factor at $n>2$. A prime $\lambda\mid C_n$ outside $2AQ\Delta n$ has reduced ratio of order $n$. Both normalizing denominators are units, and the valuation of the term is exactly $v_\lambda(C_n)$.

Set $Y=\sqrt X$. Discard tuples with any prime $\le Y$, costing $O_r(X^{r-1/2})$. Henceforth the $p_i$ avoid $2AQ\Delta M$ for large $X$. We can restrict to $a_i\le X^{r+1}$. Indeed at a failure, [the height inequality (1)](free-prime.md#1-a-statement-about-multiplicative-orders), with the primes of $2AQ\Delta$ excluded, implies
$$
 \log n\ll \operatorname{rad}(n)\log(2\operatorname{rad}(n))
 \ll_r X^{r+0.04}\log X.
$$
An exact reduced order $n$ already excludes residue characteristics dividing $n$. Since $a_i\log 2\le\log n$, the restriction follows. This is where we use the height estimate to reach arbitrary exponents.

We also remove primes of the index from the valuation problem. Outside $2AQ\Delta$, a prime $\lambda\mid n$ dividing $C_n$ requires reduced order $n/\lambda^{v_\lambda(n)}$ by reduction of the cyclotomic polynomial. This order divides $\lambda-1$ or $\lambda+1$ by Frobenius. For $\lambda\mid M$ this is impossible since $p_1>Y>M+1$. For $\lambda=p_i$ with $r\ge2$ discard all tuples with $p_j\mid p_i\pm1$ for some $j\ne i$, costing $O_r(X^{r-1}\log X)$ by summing the progression counts. For $r=1$ the required order is $M$. Orders one and two are impossible away from $2AQ\Delta$. For $M>2$ such a prime divides the nonzero term at $M$, so there are $O_{A,Q}(M)$ choices by its logarithmic size.

Consequently at a remaining failure $b_0 C_n$ is a $k$th power up to sign, for some positive integer $b_0$ supported on primes of $2AQ\Delta$ with exponents less than $k$. There are boundedly many choices. Fix one.

## 2. Auxiliary primes

Use primes $\ell\in(Y/2,Y]$ with
$$
 \ell-1=sR,\qquad R>Y^{3/5}\text{ prime},\qquad
 C=8|A\Delta|k\mid s,\qquad g^s\ne1\pmod\ell .
$$
Here $s<Y^{2/5}$, both roots can be reduced in $\mathbb F_\ell$, and we write $g=\gamma\zeta$ there with $\gamma^s=1$ and $\zeta$ of order $R$. The [auxiliary-prime estimate](../../../dominoes/lucas-density.md#2-uniform-supply-of-auxiliary-primes) supplies $\gg Y/\log Y$ choices **before** retaining only one per $R$.

For $r=1$ we need $2^{B+2}\mid\operatorname{ord}(\gamma)$. Here are details of the adaptation of [the fixed-prime argument](../../../dominoes/lucas-gaps.md#4-stronger-bound-when-a-fixed-prime-divides-the-half-gap). For a large fixed $j$, use
$$
 K_j=\mathbb Q(\zeta_{C2^{j+B+1}}),\qquad
 E_j=K_j(g^{1/2^j}).
$$
The degrees $[E_j:K_j]$ grow without bound. Indeed in $K_\infty=\bigcup K_j$ a $2^h$th root $x$ of $g$ can exist only for bounded $h$. Over $K'=\mathbb Q(\zeta_C)$ choose the automorphism $\sigma$ acting by exponent $b=1+2C$ on roots of unity of two-power order. This is induced by exponent $b$ at each level. For any $\tau\in\operatorname{Gal}(K_\infty/K')$ write $\xi=\sigma x/x$ and $\eta=\tau x/x$, both $2^h$th roots of unity. Commutativity gives $\eta^{b-1}=\tau\xi/\xi$, so $x^{b-1}/\xi$ belongs to $K'$ and has $2^h$th power $g^{b-1}$. Northcott finiteness and nontorsion bound $h$. Now $\operatorname{Gal}(E_j/K_j)$ embeds into the $2^j$th roots of unity. If its size is $2^e$, raising the chosen radical to $2^e$ places it in $K_j$, so $j-e$ is bounded.

Use the progression $\ell\equiv1\bmod C2^{j+B+1}$. The auxiliary-prime estimate retains an absolute positive fraction of primes in each fixed progression of this form. The primes where $g$ is a $2^j$th power split completely in $E_j$ apart from finitely many exceptions. Indeed all conjugates of $g$ are $g$ or $g^{-1}$, so adjoining the roots gives a Galois field and the polynomials split modulo these primes. The relative density in the progression is $1/[E_j:K_j]$ by the prime ideal theorem for the fixed field. Taking $j$ sufficiently large leaves $\gg Y/\log Y$ choices where $g$ is not a $2^j$th power. In the cyclic group of order $\ell-1$ this implies $2^{B+2}\mid\operatorname{ord}(g)$, hence the same for $\gamma$ since $R$ is odd.

**Variant for one varying prime.** Fix a nonempty finite set of primes $\mathcal P$. It suffices that some $d\in\mathcal P$ satisfies $v_d(M)\le B$. Use $Cd^{j+B+1}$ instead of $C2^{j+B+1}$ and $b=1+Cd$ in the tower, replacing the powers of two in this argument by powers of $d$. The same calculation gives $d^{B+2}\mid\operatorname{ord}(\gamma)$. In §3 take unit classes modulo $s$ and assign score zero to every other class in §6. Then $d\nmid p_1$ and $G^2$ still has order not dividing $M$. All constants may depend on $\mathcal P,B$. If $M$ has at most $L$ distinct prime divisors, take the first $L+1$ primes and $B=0$.

## 3. Isolating the varying part

Let $\mathcal B=\prod_i\{a_i-1,a_i\}$, $m_b=\prod_i p_i^{b_i}$ and $\epsilon_b=(-1)^{\sum_i(a_i-b_i)}$. The cyclotomic identity for adjoining primes not dividing $M$ gives
$$
 C_n=\beta^{\varphi(n)}\prod_{b\in\mathcal B}\Phi_M(g^{m_b})^{\epsilon_b}.
$$
Take a character $\chi$ of order $k$ in $\mathbb F_\ell^\times$. Since $2k\mid s$, signs have character one. Fix $p_i\bmod s$ with odd representatives. The character of $b_0\beta^{\varphi(n)}$ is fixed, using $\varphi(n)=\varphi(M)\prod_i p_i^{a_i-1}(p_i-1)$. The remaining factors are
$$
 \Phi_M(G_b\zeta^{x^b}),\qquad
 G_b=\gamma^{m_b},\quad x^b=\prod_i x_i^{b_i},
$$
where the $x_i=p_i\bmod R$ vary independently over $\mathbb F_R^\times$. This defines the local test on formal residue tuples. Every displayed factor is nonzero since the argument has order divisible by $R>M$. A passing test means that the entire expression for $b_0 C_n$ has character one.

**Several coordinates.** For $r\ge2$ choose a corner $c$ and integer vectors $v_1,\ldots,v_h$, $h\le r+1$, such that $D_j=c\cdot v_j>0$ and every other corner is orthogonal to at least one vector. We recall [the construction](../../../dominoes/lucas-corners.md#3-building-the-changes).

* If all exponents are one, use $c=a$ and the coordinate vectors.
* Otherwise reorder so $a_1\ge2$, and take $c=(a_1-1,a_2,\ldots,a_r)$. For $i>1$ take the vector with entries $(1-a_i,a_1-1)$ at $(1,i)$ and zero elsewhere. It kills corners with $b_1=a_1-1,b_i=a_i-1$ and has dot product $a_1-1$ with $c$.
* For $b_1=a_1$ use the two vectors $(-w,a_1,0,\ldots,0)$ for $w=a_2,a_2-1$. The dot products with $c$ are $a_2$ and $a_1+a_2-1$.

Set $D=\prod_jD_j$. If $T/t$ belongs to the $D$th powers modulo $R$, choose $u_j$ with $u_j^{D_j}=T/t$ there. Change $x_i$ to $u_j^{v_{ji}}x_i$ for change $j$. Multiply the tests over subsets $J$ of changes with exponents $(-1)^{h-|J|}\epsilon_c$. The constant cancels, and every other corner cancels by pairing subsets differing at an orthogonal change. The result is
$$
 F(z)=\chi\left(\prod_{J\subseteq\{1,\ldots,h\}}
 \Phi_M(G_c\zeta^{z(T/t)^{|J|}})^{(-1)^{h-|J|}}\right),\qquad z=x^c.
$$
Powers inside the exponent of $\zeta$ are computed modulo $R$.

**One coordinate.** At $M=1,a_1=2$ the value is $U_{p_1^2}/U_{p_1}$. Reflection fixes the numerator but changes the denominator. This explains the choice even for higher powers. Exactly one of $a_1,a_1-1$ is odd. Call it $b$, put $D=b$, $z=x_1^b$, and $G=\gamma^{p_1^b}$. Reflect $x_1$ to $-x_1$ while keeping the residue modulo $s$ fixed. The even-power factor is unchanged. Taking the ratio of tests in the appropriate order gives
$$
 F(z)=\chi\left(\frac{\Phi_M(G\zeta^z)}{\Phi_M(G\zeta^{-z})}\right).
$$
Since $p_1$ is odd, $2^{B+2}$ divides the order of $G$. Hence $G^2$ cannot be an $M$th root of unity. Put $h=0$ for the denominator clearing below.

## 4. Small multipliers for large exponents

Set $\delta=1/(1000(r+2))$. Discard auxiliary primes with $\gcd(R-1,D)>Y^\delta$. This leaves the required supply because $D\le X^{O_r(1)}$ by §1 and the construction, so $\tau(D)=Y^{o(1)}$. Before removing duplicate $R$, the number lost is at most
$$
 \sum_{\substack{d\mid D\\d>Y^\delta}}\sum_{s<Y^{2/5}}
 \left(\frac{Y}{sd}+1\right)\ll Y^{1-\delta+o(1)}.
$$
Indeed $R\equiv1\bmod d$ and $R\le Y/s$. Retain one prime per $R$, leaving $J_0\gg Y^{3/5}/\log Y$ tests. Each $R$ is coprime to all other periods $\ell'-1$.

Write $H$ for the subgroup of possible values of $z$ in §3. The distribution of $z$ is uniform on $H$, as the map is a homomorphism. Its index $d_H$ is $\gcd(R-1,c_1,\ldots,c_r)$ for several coordinates, or $\gcd(R-1,b)$ for one. In either case $d_H\mid\gcd(R-1,D)$. The subgroup of $D$th powers lies in $H$.

Choose $N=\lceil100Y^\delta\rceil$ distinct primes $W_i$ and two further distinct primes $t,T$, all at most $Y^{4\delta}$, all avoiding $Ms$, **all in one coset of the $D$th powers modulo $R$**. This is possible by the prime number theorem and pigeonholing over at most $Y^\delta$ cosets, since $Ms$ excludes only $O(\log Y)$ primes. In particular $T/t$ is an allowed multiplier in §3. The cosets $H/(t^hW_i)$ coincide. Average $F(t^h W_i u)$ over $i$ and uniform $u$ on that common coset. Applying Cauchy–Schwarz and extending the second moment to the full group gives
$$
 |\mathbb E_H F|^2\le d_H\,\mathbb E_{u\in\mathbb F_R^\times}
 \left|\frac1N\sum_i F(t^h W_i u)\right|^2.
$$

## 5. The character sum

For $i\ne j$ replace $\zeta^u$ by $y^s$, $y$ uniform on $\mathbb F_\ell^\times$, in the off-diagonal product with the second character conjugated. This adds the identity of the order-$R$ subgroup at cost $O(1/R)$, assigning bounded values there. Replace each inverse inside the character by the $(k-1)$st power. In several coordinates the resulting polynomial has factors
$$
 \Phi_M(G_c y^{s W_l t^{h-v} T^v}),\qquad
 l=i,j,\qquad v=|J|.
$$
The common denominator $t^h$ has disappeared. The degree is $O_{r,k}(s\varphi(M)Y^{4\delta(h+1)})=O_{r,k}(Y^{0.484})$.

A simple root comes from $l=i$ and the full subset. Choose a primitive $M$th root $\omega$ in the algebraic closure. Solve $y^{sW_i T^h}=\omega/G_c$ first with order prime to $W_iT$, possible since the right side has order dividing $Ms$. Then multiply by a primitive root of order $W_i T^h$. The $W_i$ part of the order excludes the other list and the $T$ part excludes every proper subset. The full-subset factor has exponent one and simple roots since $\ell$ divides neither $M$ nor the exponent of $y$.

For one coordinate the factors for $l=i,j$ involve $\Phi_M(G y^{\pm s W_l})$. Clear negative powers via
$$
 \frac{\Phi_M(G y^e)}{\Phi_M(G y^{-e})}
 =\frac{y^{e\varphi(M)}\Phi_M(G y^e)}
 {y^{e\varphi(M)}\Phi_M(G y^{-e})}.
$$
The same degree bound holds after replacing inverses. Choose $G y^{sW_i}=\omega$ with $W_i$ part of the order exactly $W_i$. This excludes both factors for $j$. At that root $G y^{-sW_i}=G^2/\omega$ is not an $M$th root, so the numerator again supplies a simple root.

The multiplicative character Weil bound (Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 5.41) now gives an absolute off-diagonal average $O_{r,k}(Y^{-0.016}+1/R)$, since a simple root excludes a $k$th power over the algebraic closure. On the sampled subgroup the only possible zeros introduced in clearing denominators are at the added identity. The diagonal therefore gives
$$
 |\mathbb E_H F|^2\le d_H/N+o(1)\le 1/100+o(1).
$$
Taking real parts shows that $F\ne1$ with probability at least $1/4$. Every change used in §3 preserves the uniform distribution on nonzero coordinates. Hence the original test fails with conditional probability at least $2^{-r-3}$, by a union bound over the at most $2^{r+1}$ tests.

## 6. Returning to integer intervals

For each retained auxiliary prime and each fixed odd residue tuple modulo $s$, center the failure indicator by its mean over the nonzero coordinates modulo $R$. Set the score to zero when any coordinate is zero modulo $R$ or even modulo $s$. It has absolute value at most one and conditional mean zero over the full residue system modulo $R$. On a passing prime tuple it is at most $-2^{-r-3}$.

Use the [interval weights](../../../dominoes/pell-box.md#combining-periods-without-taking-their-full-product) independently on intervals of length $\lceil X\rceil$. Each pair of periods has lcm at most $Y^2=X$. Distinct scores have mixed moment zero by averaging first modulo one $R$, coprime to the other period. The sum of the scores thus has second moment at most $J_0$. Every passing tuple has squared sum at least $2^{-2r-6}J_0^2$ and weight at least $(4\lceil X\rceil)^{-r}$. This gives $O_r(X^r/J_0)$ tuples per multiplier $b_0$, as claimed.

The [local checks](power-box.py) compare against integer Lehmer recurrences in finite fields. They test 8,340 reflections and 9,270 mixed differences, including 7,130 cases in proper subgroups, with 96,400 checks of the cleared exponents. Run `python3 -B power-box.py` with SymPy. The analytic estimates and this argument are on paper and await independent review. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, code and exposition.
